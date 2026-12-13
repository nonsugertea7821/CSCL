#requires -Version 5.1
# Run from a commit ZIP. Exercise Test-Pr.ps1 without starting Docker.
$ErrorActionPreference = 'Stop'
$dev = Split-Path $PSScriptRoot -Parent
$trial = Join-Path $dev 'windows/Test-Pr.ps1'
$revision = (Split-Path (Split-Path $dev -Parent) -Leaf) -creplace '^CSCL-', ''
$mock = @{ calls = @(); fail = $false }
function docker.exe {
    $mock.calls += "$args"
    $global:LASTEXITCODE = 0
    if ($args[2] -eq 'info') { 'linux/x86_64' }
    if ($args[2] -eq 'run' -and $mock.fail) { $global:LASTEXITCODE = 1 }
}
foreach ($fail in $false,$true) {
    $mock.fail = $fail
    $mock.calls = @()
    try {
        & $trial
        if ($fail) { throw 'Expected failed run' }
    } catch {
        if (!$fail -or $_ -notlike 'Docker failed (1): run *') { throw }
    }
    $calls = $mock.calls
    if ($calls.Count -ne 4 -or $calls[1] -notmatch ' -t (cscl-dev:trial-[a-f0-9]{32}) ') {
        throw 'Unexpected trial build'
    }
    $image = $Matches[1]
    if (!$calls[1].EndsWith(" $dev") -or !$calls[2].EndsWith(" trial $revision") -or
        !$calls[2].Contains(" $image bash -ec ") -or $calls[2] -match '--mount|--volume| -v ' -or
        $calls[3] -ne "--context desktop-linux image rm $image") { throw 'Trial isolation or cleanup failed' }
}
Write-Host 'PASS trial command tests'

foreach ($fail in $false,$true) {
    $mock.calls = @()
    $mock.index = 0
    $mock.volumes = @(('a' * 64), ('b' * 64))
    function docker.exe {
        $mock.calls += "$args"
        $global:LASTEXITCODE = 0
        switch ($args[2]) {
            'info' { 'linux/x86_64' }
            'volume' {
                if ($args[3] -eq 'create') {
                    $mock.volumes[$mock.index]
                    $mock.index++
                }
            }
            'run' {
                if ($fail -and "$args" -like '*grep -Fx $2*codex') { $global:LASTEXITCODE = 1 }
            }
        }
    }
    try {
        & $trial -Persistence
        if ($fail) { throw 'Expected failed restart' }
    } catch {
        if (!$fail -or $_ -notlike 'Docker failed (1): run *') { throw }
    }
    $runs = @($mock.calls | Where-Object { $_ -like '* --mount *' })
    if ($runs.Count -ne (4 - [int]$fail)) { throw 'Unexpected persistence run count' }
    for ($i = 0; $i -lt $runs.Count; $i++) {
        $agent = @('codex','claude')[$i % 2]
        $id = $mock.volumes[$i % 2]
        if (!$runs[$i].Contains("--mount type=volume,source=$id,target=/home/ubuntu ") -or
            !$runs[$i].EndsWith(" $revision $agent")) { throw 'Incorrect agent home' }
    }
    foreach ($id in $mock.volumes) {
        if ($mock.calls -notcontains "--context desktop-linux volume rm $id") { throw 'Missing cleanup' }
    }
    if ($mock.calls[-1] -notlike '* image rm cscl-dev:trial-*') { throw 'Missing image cleanup' }
}
Write-Host 'PASS persistence command tests'
