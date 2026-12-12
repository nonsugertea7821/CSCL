#requires -Version 5.1
[CmdletBinding()]
param([switch]$AtLogon)
$ErrorActionPreference = 'Stop'
$state = Join-Path $env:LOCALAPPDATA 'CSCL'
New-Item -ItemType Directory -Force -Path $state | Out-Null
$lock = [IO.File]::Open((Join-Path $state 'update.lock'), 'OpenOrCreate', 'ReadWrite', 'None')
function Invoke-Docker {
    & docker.exe @args
    if ($LASTEXITCODE -ne 0) { throw "Docker failed ($LASTEXITCODE): $args" }
}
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
    try {
        & wsl.exe --update
        if ($LASTEXITCODE -ne 0) { throw "WSL update failed ($LASTEXITCODE)" }
        Invoke-Docker desktop start --timeout 300
        Wait-Engine
        Invoke-Docker desktop update --quiet
        Start-Sleep -Seconds 10
        Wait-Engine
        $context = Split-Path $PSScriptRoot -Parent
        Invoke-Docker --context desktop-linux build --pull --no-cache -t cscl-dev:candidate $context
        Invoke-Docker --context desktop-linux run --rm --cap-drop=ALL --security-opt=no-new-privileges cscl-dev:candidate cscl-check
        Invoke-Docker --context desktop-linux tag cscl-dev:candidate cscl-dev:current
        Invoke-Docker --context desktop-linux image inspect --format '{{.Id}}' cscl-dev:current
        Set-Content -Path $stamp -Value $boot -Encoding Ascii
    } finally {
        Stop-Transcript | Out-Null
    }
} finally {
    $lock.Dispose()
}
