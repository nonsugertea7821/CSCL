#requires -Version 5.1
[CmdletBinding()]
param()
$ErrorActionPreference = 'Stop'
. "$PSScriptRoot/Project.ps1"
$lock = Lock-Cscl
try {
    if (Test-SessionActive) { throw 'Close CSCL shells before updating.' }
    Update-CsclImage
} finally {
    $lock.Dispose()
}
