#requires -Version 5.1
param([string]$Command='help',[string]$Target,[string]$Value,[string]$Id)
$ErrorActionPreference = 'Stop'
. "$PSScriptRoot/Project.ps1"
$agents = 'codex','claude'
function Select-Agents($Which) {
    if ($Which -eq 'all') { return $agents }
    if ($Which -notin $agents) { throw 'Choose codex, claude or all' }
    return $Which.ToLowerInvariant()
}
function Show-Development {
    Write-Host "Launcher $PSScriptRoot"
    Engine ps -a --filter label=cscl.session
    Engine ps --filter label=cscl.manager
    Engine image ls cscl-dev
    Engine volume ls --filter 'name=^cscl-'
    Engine system df
    $map = Get-HomeMap
    foreach ($who in $map.Keys) {
        Write-Host "$who $($map[$who])"
        Show-Home $who $map[$who] (Get-DevImage)
    }
}
switch ($Command.ToLowerInvariant()) {
    'help' {
        'cscl-dev codex | claude | shell AGENT | status | stop [AGENT] | update | rollback'
        'doctor | verify | logs AGENT | restore AGENT_OR_ALL SHA | test-recovery SHA | clean'
        'experiment list | experiment inspect|stop|destroy ID'
        return
    }
    'codex' { Start-Development codex codex; return }
    'claude' { Start-Development claude claude; return }
    'shell' {
        if ($Target -notin $agents) { throw 'Choose codex or claude' }
        Start-Development $Target.ToLowerInvariant() bash
        return
    }
}
Assert-Engine
switch ($Command.ToLowerInvariant()) {
    'update' { & "$PSScriptRoot/Update.ps1" }
    'rollback' {
        $lock = Lock-Cscl
        try {
            if (Test-SessionActive) { throw 'Close CSCL sessions first' }
            $previous = Get-DevImage previous
            if (!$previous) { throw 'Missing previous image' }
            Engine tag $previous cscl-dev:current
        } finally { $lock.Dispose() }
    }
    'doctor' { Engine version; Show-Development }
    'status' { Show-Development }
    'stop' {
        if (!$Target) { $Target = 'all' }
        $map = Get-HomeMap
        foreach ($who in (Select-Agents $Target)) {
            $cid = Get-SessionId $who
            if (!$cid) { continue }
            if ($map[$who]) { Show-Home $who $map[$who] (Get-DevImage) }
            Engine ps --filter "label=cscl.manager=$cid"
            Engine exec -w /home/ubuntu/CSCL $cid cscl-session record
            Engine stop -t 5 $cid
        }
    }
    'verify' {
        $image = Get-DevImage
        if (!$image) { throw 'Run update first' }
        Engine run --rm --pull=never --cap-drop=ALL --security-opt=no-new-privileges $image cscl-check
    }
    'logs' {
        if ($Target -notin $agents) { throw 'Choose codex or claude' }
        $volume = (Get-HomeMap)[$Target]
        Confirm-AgentHome $Target $volume
        Engine run --rm --read-only --network=none --cap-drop=ALL --security-opt=no-new-privileges --mount "type=volume,src=$volume,dst=/home/ubuntu,readonly" --entrypoint bash (Get-DevImage) -c 'tail -n 100 ~/.cscl-logs/*.log'
    }
    'restore' { Restore-Development (Select-Agents $Target) $Value }
    'test-recovery' { Restore-Development $agents $Target -TestOnly }
    'clean' {
        $lock = Lock-Cscl
        try {
            if (Test-SessionActive) { throw 'Close CSCL sessions first' }
            $tags = @(Engine image ls cscl-dev --filter label=org.cscl.dev=1 --format '{{.Tag}}' | Where-Object { $_ -cmatch '^(candidate|trial-[a-f0-9]{32})$' })
            if ($tags.Count -and (Read-Host "Remove these tags: $tags ? Type REMOVE") -ceq 'REMOVE') {
                foreach ($tag in $tags) { Engine image rm "cscl-dev:$tag" }
            }
        } finally { $lock.Dispose() }
    }
    'experiment' {
        if ($Target -eq 'list') {
            foreach ($who in $agents) {
                $cid = Get-SessionId $who
                if ($cid) { Engine exec $cid cscl-exp list }
            }
        } else {
            if ($Target -notin 'inspect','stop','destroy' -or $Value -cnotmatch '^(codex|claude)-[a-f0-9]{32}$') { throw 'Expected operation and ID' }
            $cid = Get-SessionId $Matches[1]
            if (!$cid) { throw 'Start the owner session first' }
            Engine exec $cid cscl-exp $Target $Value
        }
    }
    default { throw 'Use cscl-dev help' }
}
