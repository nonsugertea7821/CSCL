#requires -Version 5.1
[CmdletBinding()]
param()
$ErrorActionPreference = 'Stop'
$dev = Split-Path $PSScriptRoot -Parent
$root = Split-Path (Split-Path $dev -Parent) -Leaf
if ($root -cnotmatch '^CSCL-([a-f0-9]{64})$') {
    throw 'Use the GitHub ZIP for a full commit SHA. Keep the CSCL-<sha> folder name.'
}
$revision = $Matches[1]
$image = 'cscl-dev:trial-' + [guid]::NewGuid().ToString('N')

function Invoke-TrialDocker {
    & docker.exe --context desktop-linux @args
    if ($LASTEXITCODE -ne 0) { throw "Docker failed ($LASTEXITCODE): $args" }
}

$platform = Invoke-TrialDocker info --format '{{.OSType}}/{{.Architecture}}'
if ($platform -notin 'linux/x86_64','linux/amd64') {
    throw "Expected Docker Desktop Linux x86-64, got $platform"
}
Write-Host "CSCL trial $revision"
Write-Host "Temporary image $image"
Invoke-TrialDocker build --pull --no-cache -t $image $dev
try {
    # start.sh clones the repository into the disposable container. Check the PR head.
    $check = 'git checkout --detach $1; git rev-parse HEAD | grep -Fx $1; codex --version; claude --version; cscl-check'
    Invoke-TrialDocker run --pull=never --rm --cap-drop=ALL --security-opt=no-new-privileges $image bash -ec $check trial $revision
} finally {
    Invoke-TrialDocker image rm $image
}
Write-Host "PASS CSCL trial $revision"
