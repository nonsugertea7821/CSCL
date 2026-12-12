#requires -Version 5.1
[CmdletBinding()]
param([Parameter(Mandatory)][ValidateSet('codex','claude')][string]$Agent)
$ErrorActionPreference = 'Stop'
$Agent = $Agent.ToLowerInvariant()
& docker.exe --context desktop-linux run --rm -it --name "cscl-$Agent" --pull=never --init --cap-drop=ALL --security-opt=no-new-privileges --mount "type=volume,source=cscl-$Agent-home,target=/home/ubuntu" cscl-dev:current bash
if ($LASTEXITCODE -ne 0) { throw "Docker failed ($LASTEXITCODE)" }
