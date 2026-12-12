function Get-DesktopStatus {
    $status = (Invoke-Docker desktop status --format json | ConvertFrom-Json).Status
    if ($status -notin 'running','stopped') { throw "Unexpected Docker Desktop status: $status" }
    return $status
}

function Stop-IdleDesktop {
    if ((Get-DesktopStatus) -eq 'stopped') { return }
    if (Invoke-Docker --context desktop-linux ps --quiet) {
        Write-Warning 'Containers still running. Leaving Docker Desktop open.'
        return
    }
    Invoke-Docker desktop stop --timeout 120
}
