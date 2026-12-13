"""Make the attested manifest from the exact inputs used by both builds."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time
import sys
from sources import repair_inputs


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
    prior = len(sys.argv) > 1
    bundle = Path(sys.argv[1] if prior else 'bundle').resolve()
    root = Path.cwd()
    if prior:
        os.chdir(bundle)
    subprocess.run(['docker', 'run', '--rm', '-v', f'{bundle}:/scan:ro',
                    'aquasec/trivy:0.69.3@sha256:bcc376de8d77cfe086a917230e818dc9f8528e3c852f7b1aff648949b6258d1c',
                    'image', '--input', '/scan/image.tar', '--scanners', 'vuln',
                    '--pkg-types', 'os', '--format', 'json'], stdout=Path('os.json').open('wb'), check=True)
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
    if prior:
        old = json.loads(Path('audit.json').read_text())
        old.pop('deployed', None)
        old.update(findings=findings, built=int(time.time()))
        (root/'deployed.json').write_text(json.dumps(old))
        return
    image = subprocess.check_output(['docker', 'image', 'inspect', '--format', '{{.Id}}',
                                     'cscl-dev:trial-ci'], text=True).strip().removeprefix('sha256:')
    record = dict(revision=os.environ['GITHUB_SHA'], built=int(time.time()), image=image,
                  launcher=digest(bundle/'cscl-dev.exe'), archive=digest(bundle/'image.tar'),
                  lock=digest(bundle/'Cargo.lock'), npm=digest(bundle/'package-lock.json'),
                  sources={p.as_posix(): digest(p) for p in repair_inputs()},
                  resolution=json.loads(Path('resolution.json').read_text()),
                  rustsec=cargo.get('database'), npm_report=npm['auditReportVersion'],
                  os_scan=os_scan.get('CreatedAt'), findings=findings)
    if Path('deployed.json').exists():
        record['deployed'] = json.loads(Path('deployed.json').read_text())
    (bundle/'audit.json').write_text(json.dumps(record, indent=2))


if __name__ == '__main__':
    report()
