$ErrorActionPreference = 'Stop'
$env:LOCALAPPDATA = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString('N'))
. "$PSScriptRoot/../windows/option/Desktop.ps1"
function Invoke-Docker {
    if ($args[1] -eq 'status') { return (@{ Status=$stateName } | ConvertTo-Json) }
    if ($args[1] -eq 'stop') { $script:stops++; return }
    if ($busy) { 'running-id' }
}
$stops = 0
$stateName = 'stopped'
Stop-IdleDesktop
$stateName = 'running'
$busy = $true
Stop-IdleDesktop
if ($stops) { throw 'Busy or stopped Desktop touched' }
$busy = $false
Stop-IdleDesktop
if ($stops -ne 1) { throw 'Desktop still running' }
if (Test-SessionActive) { throw 'Unexpected lease' }
$lease = [IO.File]::Open($sessionFile, 'Open', 'Read', 'Read')
try { if (-not (Test-SessionActive)) { throw 'Missing lease' } } finally { $lease.Dispose() }
Get-ChildItem "$PSScriptRoot/../windows/option/*.ps1" | ForEach-Object {
    [void][scriptblock]::Create((Get-Content -Raw $_.FullName))
}
