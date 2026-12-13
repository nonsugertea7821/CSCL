# State is private to this Windows user. Updates and home pointer switches
# take place under Lock-Cscl. Never infer ownership from a Docker name alone.
function Engine {
    Invoke-Docker --context desktop-linux @args
}

function Assert-Engine {
    $platform = Engine info --format '{{.OSType}}/{{.Architecture}}'
    if ($platform -notin 'linux/x86_64','linux/amd64') { throw 'Start Docker Desktop in Linux x64 mode.' }
}

function Get-DevImage([string]$Tag = 'current') {
    $id = Engine image ls --no-trunc -q "cscl-dev:$Tag"
    if (!$id) { return }
    if ($id -notmatch '^sha256:[0-9a-f]{64}$' -or
        (Engine image inspect --format '{{json .Config.Labels}}' $id | ConvertFrom-Json).'org.cscl.dev' -ne '1') {
        throw "Check ownership of cscl-dev:$Tag"
    }
    return $id
}

function Get-HomeMap {
    $map = @{}
    $file = Join-Path $state 'homes.json'
    if (Test-Path -LiteralPath $file) {
        $saved = [IO.File]::ReadAllText($file) | ConvertFrom-Json
        foreach ($key in 'codex','claude') {
            if ($saved.$key) {
                if ($saved.$key -cnotmatch "^cscl-$key-[a-f0-9]{32}$") { throw 'Invalid home record' }
                $map[$key] = $saved.$key
            }
        }
    }
    return $map
}

function Save-HomeMap($Map) {
    $file = Join-Path $state 'homes.json'
    $temp = "$file.$([guid]::NewGuid().ToString('N'))"
    [IO.File]::WriteAllText($temp, ($Map | ConvertTo-Json))
    if ([IO.File]::Exists($file)) { [IO.File]::Replace($temp, $file, "$file.bak") }
    else { [IO.File]::Move($temp, $file) }
}

function New-AgentHome($Who) {
    $name = "cscl-$Who-" + [guid]::NewGuid().ToString('N')
    $created = Engine volume create --label "cscl.home=$Who" $name
    if ($created -cne $name) { throw 'Unexpected volume name' }
    return $name
}

function Confirm-AgentHome($Who,$Volume) {
    $labels = Engine volume inspect --format '{{json .Labels}}' $Volume | ConvertFrom-Json
    if ($labels.'cscl.home' -cne $Who) { throw 'Home mismatch. Run doctor and restore.' }
}

function Get-SessionId($Who) {
    Engine ps -q --no-trunc --filter "label=cscl.session=$Who" --filter "name=^/cscl-$Who$"
}

function Show-Home($Who,$Volume,$Image) {
    Confirm-AgentHome $Who $Volume
    Engine run --rm --network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges --mount "type=volume,src=$Volume,dst=/home/ubuntu,readonly" --workdir /home/ubuntu/CSCL --entrypoint cscl-session $Image status
}

function Invoke-Session($Who,$Volume,$Image,$Program,[string]$Revision='', [switch]$Existing) {
    $name = "cscl-$Who"
    $existingFlag = [int]$Existing.IsPresent
    $id = Engine run --pull=never --rm -d --init --name $name --label "cscl.session=$Who" --cap-drop=ALL --security-opt=no-new-privileges --mount "type=volume,src=$Volume,dst=/home/ubuntu" --env "CSCL_AGENT=$Who" --env "CSCL_IMAGE=$Image" --env "CSCL_EXISTING=$existingFlag" --env "CSCL_REVISION=$Revision" --entrypoint /bin/sleep $Image infinity
    if ($id -cnotmatch '^[a-f0-9]{64}$') { throw 'Unexpected session ID' }
    $job = $null
    try {
        Engine exec $id cscl true
        Engine exec $id cscl-exp _relay recover
        $job = Start-Job -FilePath "$PSScriptRoot/Relay.ps1" -ArgumentList $id,$Who,$Image
        if ($Program -eq 'cscl-replay') {
            Engine exec -w /home/ubuntu/CSCL $id cscl-replay
        } else {
            Engine exec -it -w /home/ubuntu/CSCL $id cscl-session $Program
            Engine exec -w /home/ubuntu/CSCL $id cscl-session record
        }
    } finally {
        if ($job) { Remove-Job -Job $job -Force -ErrorAction SilentlyContinue }
        $running = Engine ps -q --filter "label=cscl.manager=$id"
        foreach ($child in $running) { Engine kill $child | Out-Null }
        if ((Get-SessionId $Who) -eq $id) { Engine stop -t 2 $id | Out-Null }
    }
}

function Start-Development($Who,$Program) {
    Assert-Engine
    $lock = Lock-Cscl
    try {
        $map = Get-HomeMap
        $image = Get-DevImage
        if (!$image) {
            if ($map.Count -or (Engine volume ls -q --filter 'name=^cscl-')) {
                throw 'Missing image for existing environment. Run doctor.'
            }
            Update-CsclImage | Out-Host
            $image = Get-DevImage
            if (!$image) { throw 'Image verification failed' }
        }
        $existing = $map.ContainsKey($Who)
        if (!$existing) {
            if (Engine volume ls -q --filter "name=^cscl-$Who-") { throw 'Untracked home. Run doctor.' }
            $map[$Who] = New-AgentHome $Who
            Save-HomeMap $map
        }
        Confirm-AgentHome $Who $map[$Who]
        if (!(Test-SessionActive)) { [IO.File]::WriteAllText($sessionFile, 'False') }
        $lease = [IO.File]::Open($sessionFile,'Open','Read','Read')
    } finally { $lock.Dispose() }
    try { Invoke-Session $Who $map[$Who] $image $Program -Existing:$existing }
    finally { $lease.Dispose() }
}

function Restore-Development($Targets,$Revision,[switch]$TestOnly) {
    if ($Revision -cnotmatch '^[0-9a-f]{64}$') { throw 'Provide a verified 64-character commit SHA' }
    $lock = Lock-Cscl
    try {
        if (Test-SessionActive) { throw 'Close CSCL sessions first' }
        $image = Get-DevImage
        if (!$image) { throw 'Run update first' }
        $map = Get-HomeMap
        foreach ($who in $Targets) {
            $new = New-AgentHome $who
            Write-Host "Recovery home $new"
            try {
                Engine run --rm --pull=never --cap-drop=ALL --security-opt=no-new-privileges --mount "type=volume,src=$new,dst=/home/ubuntu" --env "CSCL_AGENT=$who" --env "CSCL_REVISION=$Revision" $image cscl-check
                Invoke-Session $who $new $image cscl-replay -Existing
                $map[$who] = $new
            } finally {
                if ($TestOnly) { Engine volume rm $new }
            }
        }
        if (!$TestOnly) { Save-HomeMap $map }
        Write-Host "PASS recovery $Revision"
    } finally { $lock.Dispose() }
}
