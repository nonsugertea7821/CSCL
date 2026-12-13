"""Resolve a single release against the public registries at a UTC cutoff."""
import json
import re
import subprocess
import threading
import tomllib
from datetime import datetime, timedelta, timezone
from functools import lru_cache
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import quote
from urllib.request import urlopen

HOLD = timedelta(hours=168)
REGISTRY = 'https://registry.npmjs.org/'
INDEX = 'https://index.crates.io/'
CRATES = 'registry+https://github.com/rust-lang/crates.io-index'


def eligible(published, now):
    if not published:
        return False
    stamp = datetime.fromisoformat(published)
    return stamp.tzinfo is not None and stamp <= now - HOLD


@lru_cache(maxsize=None)
def fetch(url):
    with urlopen(url, timeout=45) as response:
        if response.url != url:
            raise ValueError('unexpected registry redirect')
        return response.read()


def crate_path(name):
    n = name.lower()
    prefix = str(len(n)) if len(n) < 3 else '3/' + n[0] if len(n) == 3 else n[:2] + '/' + n[2:4]
    return prefix + '/' + n


def allowed_rows(path, now):
    for line in fetch(INDEX + path).splitlines():
        row = json.loads(line)
        if eligible(row.get('pubtime'), now) and not row['yanked']:
            yield line


class SparseIndex(BaseHTTPRequestHandler):
    # Only expose eligible versions to stable Cargo, including transitive crates.
    def do_GET(self):
        if self.path == '/config.json':
            body = b'{"dl":"https://static.crates.io/crates"}'
        elif re.fullmatch(r'/[a-z0-9_-]{1,2}/(?:[a-z0-9_-]{1,2}/)?[a-z0-9_-]+', self.path):
            body = b'\n'.join(allowed_rows(self.path[1:], self.server.now)) + b'\n'
        else:
            return self.send_error(404)
        self.send_response(200)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def verify(now):
    for pkg in tomllib.loads(Path('Cargo.lock').read_text())['package']:
        if pkg['name'] == 'cscl-tools' and 'source' not in pkg:
            continue
        rows = map(json.loads, allowed_rows(crate_path(pkg['name']), now))
        if pkg['source'] != CRATES or not any(
            row['vers'] == pkg['version'] and row['cksum'] == pkg['checksum'] for row in rows
        ):
            raise ValueError(pkg['name'])
    for path, pkg in json.loads(Path('package-lock.json').read_text())['packages'].items():
        if not path:
            continue
        name = pkg.get('name', path.split('node_modules/')[-1])
        meta = json.loads(fetch(REGISTRY + quote(name, safe='@').replace('%2F', '%2f')))
        version = pkg['version']
        dist = meta['versions'][version]['dist']
        if not (eligible(meta['time'].get(version), now)
                and pkg['resolved'].startswith(REGISTRY)
                and dist['tarball'] == pkg['resolved']
                and pkg['integrity'].startswith('sha512-')
                and pkg['integrity'] == dist['integrity']):
            raise ValueError(name)


def resolve():
    now = datetime.now(timezone.utc).replace(microsecond=0)
    cutoff = (now - HOLD).isoformat()
    with ThreadingHTTPServer(('127.0.0.1', 0), SparseIndex) as server:
        server.now = now
        threading.Thread(target=server.serve_forever, daemon=True).start()
        source = f'source.aged.registry="sparse+http://127.0.0.1:{server.server_port}/"'
        try:
            subprocess.run(['cargo', '--config', 'source.crates-io.replace-with="aged"',
                            '--config', source, 'generate-lockfile'], check=True)
        finally:
            server.shutdown()
    if Path('package-lock.json').exists():
        raise ValueError('resolve in a clean checkout')
    subprocess.run(['npm', 'install', '--package-lock-only', '--ignore-scripts', '--no-audit',
                    '--no-fund', '--registry', REGISTRY, '--before', cutoff], check=True)
    verify(now)
    Path('resolution.json').write_text(json.dumps(dict(resolved=now.isoformat(), cutoff=cutoff)))
    print('Verified dependency publication cutoff', cutoff)


if __name__ == '__main__':
    resolve()
