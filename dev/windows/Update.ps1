#requires -Version 5.1
[CmdletBinding()]
param([switch]$AtLogon)
$ErrorActionPreference = 'Stop'
. "$PSScriptRoot/Desktop.ps1"
$lock = Lock-Desktop
function Wait-Engine {
    for ($i = 0; $i -lt 60; $i++) {
        $os = & docker.exe --context desktop-linux info --format '{{.OSType}}' 2>$null
        if ($LASTEXITCODE -eq 0 -and $os -eq 'linux') { return }
        Start-Sleep -Seconds 5
    }
    throw 'Docker Desktop Linux engine is unavailable'
}
try {
    $boot = (Get-CimInstance Win32_OperatingSystem).LastBootUpTime.ToUniversalTime().Ticks.ToString()
    $stamp = Join-Path $state 'last-success.txt'
    if ($AtLogon -and (Test-Path $stamp) -and (Get-Content $stamp -Raw).Trim() -eq $boot) { return }
    Start-Transcript -Path (Join-Path $state 'update.log') -Force | Out-Null
    $startedHere = $false
    try {
        if (Test-SessionActive) { throw 'Close CSCL shells before updating.' }
        & wsl.exe --update
        if ($LASTEXITCODE -ne 0) { throw "WSL update failed ($LASTEXITCODE)" }
        $startedHere = (Get-DesktopStatus) -eq 'stopped'
        if ($startedHere) { Invoke-Docker desktop start --timeout 300 }
        Wait-Engine
        if (Invoke-Docker --context desktop-linux ps --quiet) {
            throw 'Close running containers before updating.'
        }
        Invoke-Docker desktop update --quiet
        Start-Sleep -Seconds 10
        Wait-Engine
        $context = Split-Path $PSScriptRoot -Parent
        Invoke-Docker --context desktop-linux build --pull --no-cache -t cscl-dev:candidate $context
        Invoke-Docker --context desktop-linux run --rm --cap-drop=ALL --security-opt=no-new-privileges cscl-dev:candidate cscl-check
        Invoke-Docker --context desktop-linux tag cscl-dev:candidate cscl-dev:current
        Invoke-Docker --context desktop-linux image inspect --format '{{.Id}}' cscl-dev:current
    } finally {
        try {
            if ($startedHere) { Stop-IdleDesktop }
        } finally {
            Stop-Transcript | Out-Null
        }
    }
    Set-Content -Path $stamp -Value $boot -Encoding Ascii
} finally {
    $lock.Dispose()
}
