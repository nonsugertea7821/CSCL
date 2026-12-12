# Shared by Update.ps1 and Start.ps1. Never stop Docker started outside CSCL.
$state = Join-Path $env:LOCALAPPDATA 'CSCL'
New-Item -ItemType Directory -Force -Path $state | Out-Null
$sessionFile = Join-Path $state 'sessions.lock'

function Lock-Desktop {
    $path = Join-Path $state 'update.lock'
    for ($attempt = 0; ; $attempt++) {
        try {
            return [IO.File]::Open($path, 'OpenOrCreate', 'ReadWrite', 'None')
        } catch [IO.IOException] {
            if ($attempt -ge 900) { throw 'CSCL Docker operation still in progress.' }
            if ($attempt -eq 0) { Write-Host 'Waiting for CSCL Docker operation...' }
            Start-Sleep -Seconds 1
        }
    }
}

function Test-SessionActive {
    try {
        $probe = [IO.File]::Open($sessionFile, 'OpenOrCreate', 'ReadWrite', 'None')
        $probe.Dispose()
        return $false
    } catch [IO.IOException] {
        return $true
    }
}

function Invoke-Docker {
    & docker.exe @args
    if ($LASTEXITCODE -ne 0) { throw "Docker failed ($LASTEXITCODE): $args" }
}

function Get-DesktopStatus {
    $status = (Invoke-Docker desktop status --format json | ConvertFrom-Json).Status
    if ($status -notin 'running','stopped') { throw "Unexpected Docker Desktop status: $status" }
    return $status
}

function Stop-IdleDesktop {
    if ((Get-DesktopStatus) -eq 'stopped') { return }
    if (Invoke-Docker --context desktop-linux ps --quiet) {
        Write-Warning 'Containers still running. Leaving Docker Desktop open.'
        return
    }
    Invoke-Docker desktop stop --timeout 120
}
