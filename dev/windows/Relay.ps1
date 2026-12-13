# One background job per development container. All Docker arguments except
# the validated run ID come from this trusted script or the local launcher.
param([string]$Container,[string]$Agent,[string]$Image)
$ErrorActionPreference = 'Stop'
function Send-Status($Mode) {
    & docker.exe --context desktop-linux exec $Container cscl-exp _relay $Mode $runId
}
while ($true) {
    $request = & docker.exe --context desktop-linux exec $Container cscl-exp _relay next
    if ($LASTEXITCODE) { return }
    if ($request -isnot [string] -or $request.Length -gt 18874432) { throw 'Invalid frame size' }
    $fields = $request.Split(' ')
    if ($fields.Length -ne 2 -or $fields[0] -cnotmatch "^$Agent-[a-f0-9]{32}$" -or
        $fields[1] -cmatch '[^a-zA-Z0-9+/=]') { throw 'Invalid experiment frame' }
    $runId = $fields[0]
    $name = "cscl-run-$runId"
    $process = New-Object System.Diagnostics.Process
    $process.StartInfo.FileName = (Get-Command docker.exe -CommandType Application).Source
    $process.StartInfo.Arguments = "--context desktop-linux run -i --rm --pull=never --name $name --label cscl.manager=$Container --network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges --pids-limit=32 --cpus=1 --memory=256m --memory-swap=256m --tmpfs /tmp:rw,exec,nosuid,nodev,size=16m --log-driver=none --env CSCL_RUNNER=1 --entrypoint /usr/bin/timeout $Image -k 1 15 /usr/local/bin/cscl-exp _execute"
    $process.StartInfo.UseShellExecute = $false
    $process.StartInfo.RedirectStandardInput = $true
    $process.StartInfo.RedirectStandardOutput = $true
    $process.StartInfo.StandardOutputEncoding = [Text.Encoding]::ASCII
    $stopped = $false
    try {
        $null = $process.Start()
        $output = $process.StandardOutput.ReadToEndAsync()
        $process.StandardInput.WriteLine($fields[1])
        $process.StandardInput.Close()
        while (!$process.WaitForExit(250)) {
            if ((Send-Status cancelled) -eq '1') {
                $id = & docker.exe --context desktop-linux ps -q --no-trunc --filter "label=cscl.manager=$Container" --filter "name=^/$name$"
                if ($id -match '^[a-f0-9]{64}$') {
                    $null = & docker.exe --context desktop-linux kill $id
                    $stopped = $LASTEXITCODE -eq 0
                }
            }
        }
        $answer = $output.GetAwaiter().GetResult().Trim()
        if ($stopped) { Send-Status stopped }
        elseif ($process.ExitCode -or !$answer -or $answer.Length -gt 18874368 -or $answer -cmatch '[^a-zA-Z0-9+/=]') { Send-Status error }
        else {
            $answer | & docker.exe --context desktop-linux exec -i $Container cscl-exp _relay deliver $runId
            if ($LASTEXITCODE) { throw 'Result delivery failed' }
        }
    } catch {
        Send-Status error
        Write-Warning $_
    } finally {
        $process.Dispose()
    }
}
