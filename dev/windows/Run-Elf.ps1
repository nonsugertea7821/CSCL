#requires -Version 5.1
[CmdletBinding()]
param(
    [Parameter(Mandatory)][ValidateSet('codex','claude')][string]$Agent,
    [Parameter(Mandatory)][string]$Path
)
$ErrorActionPreference = 'Stop'
$Agent = $Agent.ToLowerInvariant()
$payload = & docker.exe --context desktop-linux exec "cscl-$Agent" python3 -I /usr/local/lib/cscl-elf.py $Path
if ($LASTEXITCODE -ne 0 -or !$payload) { throw 'ELF export failed' }
$payload | & docker.exe --context desktop-linux run --pull=never --rm -i --network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges --pids-limit=32 --cpus=1 --memory=256m --memory-swap=256m --tmpfs "/tmp:rw,exec,nosuid,nodev,size=16m" --log-driver=none --entrypoint python3 cscl-dev:current -I /usr/local/lib/cscl-elf.py
if ($LASTEXITCODE -ne 0) { throw 'ELF runner failed' }
