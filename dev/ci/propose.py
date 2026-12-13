"""Prepare direct dependency range changes separately from release decisions."""
import json
from pathlib import Path
import re
import tomllib
from datetime import datetime, timezone
from urllib.parse import quote
from resolve import allowed_rows, crate_path, eligible, fetch, REGISTRY


def stable(version):
    return bool(re.fullmatch(r'[0-9]+\.[0-9]+\.[0-9]+', version))


def numbers(version):
    return tuple(map(int, version.split('.')))


def compatible(current, target):
    for a, b in zip(numbers(current), numbers(target)):
        if a != b:
            return False
        if a:
            return True
    return True


def propose(now):
    manifest = Path('Cargo.toml')
    source = manifest.read_text()
    rust = tomllib.loads(source)
    deps = dict(rust['dependencies'])
    for target in rust.get('target', {}).values():
        deps.update(target.get('dependencies', {}))
    for name, spec in deps.items():
        current = spec if isinstance(spec, str) else spec['version']
        versions = [json.loads(row)['vers'] for row in allowed_rows(crate_path(name), now)]
        target = max(filter(stable, versions), key=numbers)
        if numbers(target) > numbers(current) and not compatible(current, target):
            print(name, current, '->', target)
            source = re.sub(r'(?m)^(' + re.escape(name) + r' *= *(?:\{version *= *)?")'
                            + re.escape(current) + '"', lambda m: m[1] + target + '"', source)
    manifest.write_text(source)
    npm = Path('package.json')
    data = json.loads(npm.read_text())
    for name, spec in data['dependencies'].items():
        current = spec.removeprefix('^')
        meta = json.loads(fetch(REGISTRY + quote(name, safe='@').replace('%2F', '%2f')))
        target = max((v for v, info in meta['versions'].items()
                      if stable(v) and not info.get('deprecated') and eligible(meta['time'].get(v), now)),
                     key=numbers)
        if numbers(target) > numbers(current) and not compatible(current, target):
            print(name, current, '->', target)
            data['dependencies'][name] = '^' + target
    npm.write_text(json.dumps(data, indent=2) + '\n')


if __name__ == '__main__':
    propose(datetime.now(timezone.utc))
