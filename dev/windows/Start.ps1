#requires -Version 5.1
[CmdletBinding()]
param([Parameter(Mandatory)][ValidateSet('codex','claude')][string]$Agent)
$ErrorActionPreference = 'Stop'
$Agent = $Agent.ToLowerInvariant()
. "$PSScriptRoot/Project.ps1"
$lock = Lock-Cscl
try {
    if (-not (Test-SessionActive)) {
        [IO.File]::WriteAllText($sessionFile, 'False')
    }
    $session = [IO.File]::Open($sessionFile, 'Open', 'Read', 'Read')
} finally {
    $lock.Dispose()
}
try {
    Start-CsclShell $Agent
} finally {
    $session.Dispose()
}
