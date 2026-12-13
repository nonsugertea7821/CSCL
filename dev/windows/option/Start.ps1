#requires -Version 5.1
[CmdletBinding()]
param([Parameter(Mandatory)][ValidateSet('codex','claude')][string]$Agent)
$ErrorActionPreference = 'Stop'
$Agent = $Agent.ToLowerInvariant()
. "$PSScriptRoot/Desktop.ps1"
$session = $null
$lock = Lock-Cscl
try {
    try {
        # The first shell records ownership. An exclusive probe detects stale files.
        if (-not (Test-SessionActive)) {
            $owned = (Get-DesktopStatus) -eq 'stopped'
            [IO.File]::WriteAllText($sessionFile, $owned.ToString())
        }
        $session = [IO.File]::Open($sessionFile, 'Open', 'Read', 'Read')
        if ((Get-DesktopStatus) -eq 'stopped') { Invoke-Docker desktop start --timeout 300 }
    } finally {
        $lock.Dispose()
    }
    # The outer lease also keeps optional Desktop ownership alive.
    & "$PSScriptRoot/../../cscl-dev.exe" $Agent
    if ($LASTEXITCODE) { throw "Session failed ($LASTEXITCODE)" }
} finally {
    if ($session) {
        $lock = Lock-Cscl
        try {
            $session.Dispose()
            if (-not (Test-SessionActive) -and [IO.File]::ReadAllText($sessionFile) -eq 'True') {
                Stop-IdleDesktop
            }
        } finally {
            $lock.Dispose()
        }
    }
}
