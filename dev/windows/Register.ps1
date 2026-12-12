#requires -Version 5.1
[CmdletBinding()]
param([switch]$Remove)
$ErrorActionPreference = 'Stop'
$key = 'HKCU:\Software\Microsoft\Windows\CurrentVersion\Run'
$name = 'CSCL-Update'
if ($Remove) {
    Remove-ItemProperty -Path $key -Name $name
    return
}
$script = Join-Path $PSScriptRoot 'Update.ps1'
if (-not (Test-Path -LiteralPath $script)) { throw 'Missing Update.ps1' }
$command = '"{0}\System32\WindowsPowerShell\v1.0\powershell.exe" -NoProfile -NonInteractive -ExecutionPolicy RemoteSigned -File "{1}" -AtLogon' -f $env:SystemRoot, $script
if ($command.Length -gt 260) { throw 'Move dev to a shorter local path.' }
New-ItemProperty -Path $key -Name $name -Value $command -PropertyType String -Force | Out-Null
