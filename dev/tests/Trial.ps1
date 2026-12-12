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
