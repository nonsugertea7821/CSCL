"""Make the attested manifest from the exact inputs used by both builds."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def audit(args, key):
    proc = subprocess.run(args, capture_output=True)
    if proc.returncode not in (0, 1):
        raise RuntimeError(proc.stderr.decode())
    data = json.loads(proc.stdout)
    if data.get('error') or key not in data or (proc.returncode and not data[key]):
        raise RuntimeError(str(data)[:500])
    return data


def report():
    bundle = Path('bundle')
    cargo = audit(['cargo', 'audit', '--json'], 'vulnerabilities')
    npm = audit(['npm', 'audit', '--json'], 'vulnerabilities')
    os_scan = json.loads(Path('os.json').read_text())
    findings = []
    for row in cargo['vulnerabilities']['list']:
        adv = row['advisory']
        findings.append(dict(id=adv['id'], severity=adv.get('severity')))
    for name, entry in npm['vulnerabilities'].items():
        findings.append(dict(id='npm/' + name, severity=entry.get('severity')))
        for via in entry['via']:
            if isinstance(via, dict):
                findings.append(dict(id=str(via['source']), severity=via.get('severity')))
    results = [r for r in os_scan['Results'] if r.get('Class') == 'os-pkgs']
    if not results or os_scan['Metadata']['OS']['Family'] != 'ubuntu':
        raise ValueError('Ubuntu scan missing')
    for result in results:
        for v in result.get('Vulnerabilities', []):
            findings.append(dict(id=v['VulnerabilityID'] + '/' + v['PkgName'], severity=v.get('Severity')))
    image = subprocess.check_output(['docker', 'image', 'inspect', '--format', '{{.Id}}',
                                     'cscl-dev:trial-ci'], text=True).strip().removeprefix('sha256:')
    record = dict(revision=os.environ['GITHUB_SHA'], built=int(time.time()), image=image,
                  launcher=digest(bundle/'cscl-dev.exe'), archive=digest(bundle/'image.tar'),
                  lock=digest(bundle/'Cargo.lock'), npm=digest(bundle/'package-lock.json'),
                  resolution=json.loads(Path('resolution.json').read_text()),
                  rustsec=cargo.get('database'), npm_report=npm['auditReportVersion'],
                  os_scan=os_scan.get('CreatedAt'), findings=findings)
    (bundle/'audit.json').write_text(json.dumps(record, indent=2))


if __name__ == '__main__':
    report()
