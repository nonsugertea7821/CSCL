#requires -Version 5.1
# Run in a fresh PowerShell process. All native and registry calls are mocked.
$ErrorActionPreference = 'Stop'
$windows = Join-Path (Split-Path $PSScriptRoot -Parent) 'windows'
$option = Join-Path $windows 'option'
$env:LOCALAPPDATA = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
$mock = @{ calls = @(); status = 'stopped'; busy = $false; fail = $false }
$images = @{}
$owners = @{}
$sessionIds = @{}
function Start-Job { param($FilePath,$ArgumentList) }
function Get-CimInstance { [pscustomobject]@{ LastBootUpTime = [datetime]'2026-12-12' } }
function Start-Sleep {}
function wsl.exe { $mock.calls += "wsl $args"; $global:LASTEXITCODE = 0 }
function docker.exe {
    $mock.calls += "$args"
    $global:LASTEXITCODE = 0
    switch -Wildcard ("$args") {
        'desktop status*' { @{Status=$mock.status} | ConvertTo-Json }
        'desktop start*' { $mock.status = 'running' }
        'desktop stop*' { $mock.status = 'stopped' }
        '* info *' { if ($args[-1] -match 'Architecture') { 'linux/x86_64' } else { 'linux' } }
        '* image ls *' { if ($images[$args[-1]]) { $images[$args[-1]] } }
        '* image inspect *' { '{"org.cscl.dev":"1"}' }
        '* volume create *' {
            $owners[$args[-1]] = $args[-2].Split('=')[1]
            $args[-1]
        }
        '* volume inspect *' { @{'cscl.home'=$owners[$args[-1]]} | ConvertTo-Json }
        '* tag *' { $images[$args[-1]] = 'sha256:' + ('a' * 64) }
        '* --name *' { 'b' * 64 }
        '* ps *' { if ($mock.busy) { 'other-project' } }
        '* run *' { if ($mock.fail) { $global:LASTEXITCODE = 1 } }
    }
}
function New-ItemProperty { param($Path,$Name,$Value,$PropertyType,[switch]$Force)
    $mock.calls += "register $Name $Value"
}
function Remove-ItemProperty { param($Path,$Name)
    $mock.calls += "remove $Name"
}
& "$windows/Update.ps1"
& "$windows/Start.ps1" codex
& "$windows/Start.ps1" claude
if (!($mock.calls -match 'cscl-session bash') -or $owners.Count -ne 2 -or ($mock.calls -notmatch '^--context desktop-linux ')) {
    throw "Unexpected standard operations: $($mock.calls)"
}
$cli = "$windows/cscl-dev.ps1"
& $cli codex
& $cli claude
if ($owners.Count -ne 2 -or !($mock.calls -match 'cscl-session codex') -or !($mock.calls -match 'cscl-session claude')) { throw 'Agent dispatch failed' }
& $cli update
if (!$images['cscl-dev:previous']) { throw 'Missing previous image' }
& $cli rollback
& $cli test-recovery ('c' * 64)
if (@($mock.calls -match 'volume rm').Count -ne 2) { throw 'Missing recovery cleanup' }
if (-not (Test-Path $option)) { return }
& "$option/Register.ps1"
if ($mock.calls[-1] -notlike '*option*Update.ps1" -AtLogon') { throw 'Wrong logon target' }
& "$option/Register.ps1" -Remove
if ($mock.calls[-1] -ne 'remove CSCL-Update') { throw 'Wrong logon entry' }
$mock.calls = @()
$mock.fail = $true
try { & "$option/Update.ps1"; throw 'Expected failure' }
catch { if ($_ -notlike '*Docker failed*') { throw } }
if ($mock.status -ne 'stopped' -or ($mock.calls -match ' tag ')) { throw 'Failed update cleanup' }
$mock.fail = $false
& "$option/Update.ps1"
if ($mock.status -ne 'stopped' -or !($mock.calls -match ' tag ')) { throw 'Update failed' }
$count = $mock.calls.Count
& "$option/Update.ps1" -AtLogon
if ($mock.calls.Count -ne $count) { throw 'Duplicate update' }
& "$option/Start.ps1" codex
if ($mock.status -ne 'stopped') { throw 'Desktop left running' }
$mock.status = 'running'
& "$option/Start.ps1" claude
if ($mock.status -ne 'running') { throw 'Stopped external Desktop' }
$mock.busy = $true
$mock.calls = @()
try { & "$option/Update.ps1"; throw 'Expected busy Desktop' }
catch { if ($_ -notlike '*Close running containers*') { throw } }
if ($mock.calls -match '^(wsl |desktop (stop|update))') { throw 'Other project interrupted' }
