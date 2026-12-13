#requires -Version 5.1
[CmdletBinding()]
param([switch]$Persistence,[switch]$Experiments)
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

function Test-TrialHome([string]$Agent, [string]$Volume, [string]$Action) {
    $mount = "type=volume,source=$Volume,target=/home/ubuntu"
    $script = if ($Action -eq 'write') {
        'git checkout --detach $1; test ! -e .trial-agent; echo $2 > .trial-agent'
    } else {
        'git rev-parse HEAD | grep -Fx $1; grep -Fx $2 .trial-agent; $2 --version'
    }
    Invoke-TrialDocker run --pull=never --rm --init --cap-drop=ALL --security-opt=no-new-privileges --mount $mount $image bash -ec $script trial $revision $Agent
}

function Test-TrialPersistence {
    $homes = @{}
    try {
        foreach ($agent in 'codex','claude') {
            # Docker allocates a fresh name. Only remove volumes created here.
            $volume = Invoke-TrialDocker volume create --label "cscl.trial=$image"
            if ($volume -cnotmatch '^[a-f0-9]{64}$') { throw 'Unexpected Docker volume ID' }
            $homes[$agent] = $volume
            Write-Host "Temporary home $agent $volume"
            Test-TrialHome $agent $volume write
        }
        foreach ($agent in 'codex','claude') {
            Test-TrialHome $agent $homes[$agent] read
        }
    } finally {
        $failed = @()
        foreach ($volume in $homes.Values) {
            try { Invoke-TrialDocker volume rm $volume }
            catch { $failed += $volume }
        }
        if ($failed.Count) { throw "Check temporary volumes: $failed" }
    }
    Write-Host 'PASS CSCL persistence'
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
    if ($Persistence) { Test-TrialPersistence }
    if ($Experiments) {
        . "$PSScriptRoot/Launcher.ps1"
        $trialImage = Invoke-TrialDocker image inspect --format '{{.Id}}' $image
        if ($trialImage -cnotmatch '^sha256:[a-f0-9]{64}$') { throw 'Invalid trial image' }
        foreach ($who in 'codex','claude') {
            $volume = Invoke-TrialDocker volume create --label "cscl.trial=$image"
            if ($volume -cnotmatch '^[a-f0-9]{64}$') { throw 'Invalid trial home' }
            try { Invoke-Session $who $volume $trialImage cscl-replay $revision }
            finally { Invoke-TrialDocker volume rm $volume }
        }
        Write-Host 'PASS CSCL experiments'
    }
} finally {
    Invoke-TrialDocker image rm $image
}
Write-Host "PASS CSCL trial $revision"
