#requires -Version 5.1
[CmdletBinding()]
param([Parameter(Mandatory)][ValidateSet('codex','claude')][string]$Agent)
$ErrorActionPreference = 'Stop'
& "$PSScriptRoot/cscl-dev.ps1" shell $Agent
