$state = Join-Path $env:LOCALAPPDATA 'CSCL'
New-Item -ItemType Directory -Force -Path $state | Out-Null
$sessionFile = Join-Path $state 'sessions.lock'

function Lock-Cscl {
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

$buildContext = Split-Path $PSScriptRoot -Parent

function Update-CsclImage {
    Invoke-Docker --context desktop-linux build --pull --no-cache -t cscl-dev:candidate $buildContext
    Invoke-Docker --context desktop-linux run --rm --cap-drop=ALL --security-opt=no-new-privileges cscl-dev:candidate cscl-check
    Invoke-Docker --context desktop-linux tag cscl-dev:candidate cscl-dev:current
    Invoke-Docker --context desktop-linux image inspect --format '{{.Id}}' cscl-dev:current
}

function Start-CsclShell([string]$Agent) {
    Invoke-Docker --context desktop-linux run --rm -it --name "cscl-$Agent" --pull=never --init --cap-drop=ALL --security-opt=no-new-privileges --mount "type=volume,source=cscl-$Agent-home,target=/home/ubuntu" cscl-dev:current bash
}
