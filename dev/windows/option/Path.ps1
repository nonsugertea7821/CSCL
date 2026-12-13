#requires -Version 5.1
param([switch]$Remove)
$ErrorActionPreference = 'Stop'
$bin = (Resolve-Path -LiteralPath "$PSScriptRoot/../bin").Path
if ($bin.Contains(';')) { throw 'Choose a folder without semicolons' }
$key = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey('Environment',$true)
try {
    $path = $key.GetValue('Path','',[Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
    $parts = @($path -split ';')
    if ($Remove) {
        if ($parts -notcontains $bin) { return }
        $updated = (@($parts | Where-Object { $_ -ne $bin }) -join ';')
    } else {
        if ($parts -contains $bin) { return }
        if (Get-Command cscl-dev -ErrorAction SilentlyContinue) { throw 'Name in use. Use the full launcher path.' }
        $updated = if ($path) { "$path;$bin" } else { $bin }
    }
    $kind = if ($path) { $key.GetValueKind('Path') } else { [Microsoft.Win32.RegistryValueKind]::ExpandString }
    $key.SetValue('Path',$updated,$kind)
} finally { $key.Dispose() }
Write-Host 'Sign out and back in to refresh the user PATH.'
