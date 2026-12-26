# Fetches the Lean of `lean.pin` for run.cmd, and no other: it has to have been out for three days, and is unpacked only if its sum is the one
# written there.
$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'
function Stop-With($code) { [Console]::Error.WriteLine("[FAIL] tool:lean / code:$code"); exit 1 }
$pin = @{}
Get-Content (Join-Path $PSScriptRoot 'lean.pin') | ForEach-Object { $k, $v = $_ -split ' ', 2; $pin[$k] = $v }
$out = [datetime]::ParseExact($pin.released, 'yyyy-MM-dd', [cultureinfo]::InvariantCulture)
if ((Get-Date) -lt $out.AddDays(3)) { Stop-With 'out_for_less_than_three_days' }
$cache = Join-Path $PSScriptRoot '..\.cache'
$new = Join-Path $cache ('lean.' + [guid]::NewGuid())
New-Item -ItemType Directory -Force $new | Out-Null
try {
  $name = "lean-$($pin.version)-windows"
  $zip = Join-Path $new 'lean.zip'
  [Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12
  try { Invoke-WebRequest -UseBasicParsing "https://releases.lean-lang.org/lean4/v$($pin.version)/$name.zip" -OutFile $zip } catch { Stop-With 'not_fetched' }
  if ((Get-FileHash -Algorithm SHA256 $zip).Hash -ne $pin.windows) { Stop-With 'other_sum_than_pinned' }
  tar -xf $zip -C $new
  if ($LASTEXITCODE -ne 0) { Stop-With 'not_unpacked' }
  Move-Item (Join-Path $new $name) (Join-Path $cache $pin.windows)
} finally { Remove-Item -Recurse -Force $new }
