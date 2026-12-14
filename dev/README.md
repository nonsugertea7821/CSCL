# CSCL の開発環境

Windows 11 x64、WSL 2、Docker Desktop の Linux コンテナ、GitHub CLI を使う。各 CLI は共通イメージと専用ホームを使う。以下の Windows 試験は、日常用の CSCL データと分離した環境で実施する。

## マージ前の検査（Ubuntu 24.04 x86-64）

```bash
set -e
git rev-parse HEAD
gh auth status
cd dev
mkdir -p target
rustc --edition 2021 ci/resolve.rs -o target/resolve
target/resolve
bash ci/github-cli.sh
cargo test --locked --all-targets
cargo build --release --locked --bin cscl-exp
cp target/release/cscl-exp .
docker build -t cscl-dev:staging .
cargo test --locked --bin cscl-dev -- --ignored isolated_runner --nocapture
rustc --edition 2021 tests/fixtures/probe.rs -o target/isolation-probe
```

**合格条件**　対象 SHA のクリーンな checkout（Node.js と npm を導入済み） でブロック全体が終了コード 0。通常テストの `interrupted_switch_offline_and_rollback` が `ok` となり、監査 URL の HTTP 404、署名拒否、前回許可と既知の停止の維持、HTTP 403 の拒否を満たす。実 Docker の `isolated_runner` も `ok` となり、ダミーの作業ファイル・認証情報・Docker ソケットへのアクセス拒否、結果取得、入力保全、時間超過を満たす。

## マージ前の Windows 11 実機試験の準備

レビュー対象のコミットを checkout した管理者の端末で、次を実行する。
通常のブランチ push ではこのビルドは始まらない。タグ名に対象 SHA を含めた push で明示的に開始する。

```bash
set -e
commit=$(git rev-parse HEAD)
tag="cscl-acceptance-$commit"
git tag "$tag" "$commit"
git push origin "refs/tags/$tag"
gh run list -w tools.yml -b "$tag" -e push -L 5
```

```powershell
$run = Read-Host 'Actions run ID for the acceptance tag'
gh run watch $run -R nonsugertea7821/CSCL --exit-status
if ($LASTEXITCODE) { throw 'Build or installer check failed' }
gh run view $run -R nonsugertea7821/CSCL --json jobs --jq '.jobs[] | [.name,.conclusion] | @tsv'
```

**合格条件**　`windows`、`linux`、`sign`、`install-test` が `success`、`publish` は `skipped`。以下の本番用と同じセットアップを、初期状態の Windows 11 x64 で最後まで実行する。実機試験ではタグの実行 ID とコミット SHA を使用する。

## 初期状態の Windows 11 からの導入

Windows 11 x64 に初回サインインし、管理者 PowerShell で次を実行する。
`winget` は Windows の App Installer が提供する。存在しない場合は Microsoft Store から
App Installer を導入して PowerShell を開き直す。

```powershell
Get-Command winget.exe -ErrorAction Stop
wsl.exe --install --no-distribution
if ($LASTEXITCODE -notin @(0, 3010)) { throw 'WSL installation failed' }
Restart-Computer
```

**合格条件**　WSL の導入が成功し、Windows が再起動する。再サインイン後、管理者 PowerShell で実行する。

```powershell
wsl.exe --set-default-version 2
if ($LASTEXITCODE) { throw 'Cannot select WSL 2' }
winget install --id Docker.DockerDesktop --exact --source winget --accept-source-agreements --accept-package-agreements
if ($LASTEXITCODE -notin @(0, 3010)) { throw 'Docker Desktop installation failed' }
winget install --id GitHub.cli --exact --source winget --accept-source-agreements --accept-package-agreements
if ($LASTEXITCODE -notin @(0, 3010)) { throw 'GitHub CLI installation failed' }
```

**合格条件**　Docker Desktop と GitHub CLI の導入が成功する。再起動を要求された場合は `Restart-Computer` を実行する。初回の Docker Desktop 画面で利用条件を読み、同意できる場合は同意して Linux エンジンを起動する。CSCL の導入は新しい通常権限の PowerShell で行う。

```powershell
gh auth login --hostname github.com --web
if ($LASTEXITCODE) { throw 'GitHub authentication failed' }
```

**合格条件**　ブラウザーでの認証を終え、コマンドが終了コード 0 を返す。

```powershell
$ErrorActionPreference = 'Stop'
wsl.exe --status
if ($LASTEXITCODE) { throw 'WSL unavailable' }
gh auth status
if ($LASTEXITCODE) { throw 'Run gh auth login, then retry' }
docker desktop start
docker --context desktop-linux info --format '{{.OSType}}/{{.Architecture}}' |
    ForEach-Object { if ($_ -notmatch '^linux/(x86_64|amd64)$') { throw "Unexpected engine: $_" } }
if ($LASTEXITCODE) { throw 'Docker engine unavailable' }

$repo = 'nonsugertea7821/CSCL'
$sha = Read-Host 'Expected commit SHA (64 lower-case hex)'
if ($sha -cnotmatch '^[a-f0-9]{64}$') { throw 'Invalid SHA' }
$run = Read-Host 'Actions run ID (empty for published Release)'
$name = 'CSCL-dev-env-Installer-v0.1.0-windows-x64.exe'
$root = Join-Path $env:TEMP ('CSCL acceptance ' + [guid]::NewGuid())
$download = New-Item -ItemType Directory -Path (Join-Path $root 'download') -Force
$dir = Read-Host 'Absolute path to a new directory for CSCL'
if ($dir -notmatch '^[A-Za-z]:[\\/]') { throw 'Absolute drive path required' }
$dir = [IO.Path]::GetFullPath($dir)
if (Test-Path -LiteralPath $dir) { throw 'Choose a new directory' }
$sourceRef = 'refs/heads/main'
if ($run) {
    if ($run -notmatch '^\d+$') { throw 'Invalid run ID' }
    $ci = gh api "repos/$repo/actions/runs/$run" | ConvertFrom-Json
    if ($LASTEXITCODE -or $ci.head_sha -cne $sha -or
        $ci.head_branch -cnotin @('main', "cscl-acceptance-$sha") -or
        $ci.path -cne '.github/workflows/tools.yml' -or $ci.conclusion -cne 'success') {
        throw 'Unexpected workflow run'
    }
    if ($ci.head_branch -cne 'main') { $sourceRef = "refs/tags/cscl-acceptance-$sha" }
    gh run download $run -R $repo -n cscl-dev-win-x64 -D $download.FullName
} else {
    gh release download dev-env-v0.1.0 -R $repo -p $name -D $download.FullName
}
if ($LASTEXITCODE) { throw 'Download failed' }
$exe = Join-Path $download.FullName $name
$verify = @('--repo',$repo,'--signer-workflow',"$repo/.github/workflows/tools.yml",
    '--source-ref',$sourceRef,'--source-digest',$sha)
gh attestation verify $exe @verify
if ($LASTEXITCODE) { throw 'Invalid provenance' }
$installerHash = (Get-FileHash $exe -Algorithm SHA256).Hash
& $exe --install $sha $dir
if ($LASTEXITCODE) { throw 'Install failed' }
$cli = Join-Path $dir 'bin/cscl-dev.exe'
$audit = Join-Path $dir 'bin/audit.json'
gh attestation verify $audit @verify
if ($LASTEXITCODE) { throw 'Invalid audit provenance' }
$diagnosis = & $cli diagnosis
if ($LASTEXITCODE -or ($diagnosis -join "`n") -notmatch 'Bundled decision: (ALLOW|BLOCKED)' -or
    ($diagnosis -join "`n") -notmatch "Bundled revision $sha\b") {
    throw 'Missing audit decision'
}
$diagnosis
[pscustomobject]@{ Run=$run; Commit=$sha; InstallerSHA256=$installerHash; CLI=$cli }
```

**合格条件**　来歴確認と導入が終了コード 0。診断が対象 SHA と `Bundled decision: ALLOW` または `BLOCKED` を表示する。通常起動の試験には `ALLOW` の配布物を用いる。指定したディレクトリ直下に `bin/cscl-dev.exe` が存在する。PR の実機試験ではタグの実行 ID を、マージ後・公開前の試験では main の実行 ID を入力する。

```powershell
$before = (Get-FileHash $cli).Hash
& $exe --install $sha $dir
if ($LASTEXITCODE -eq 0 -or (Get-FileHash $cli).Hash -ne $before) {
    throw 'Existing installation was overwritten'
}
$changed = Join-Path $root 'modified.exe'
Copy-Item $exe $changed
$stream = [IO.File]::Open($changed, [IO.FileMode]::Append)
try { $stream.WriteByte(0) } finally { $stream.Dispose() }
gh attestation verify $changed @verify
if ($LASTEXITCODE -eq 0) { throw 'Modified installer accepted' }
```

**合格条件**　既存パスへの導入と改変 EXE の来歴確認が非ゼロで終了し、既存のランチャーの SHA-256 は変わらない。

## 共通環境とホームの分離（Windows 11）

最初の PowerShell で次を実行し、開いたシェルを維持する。

```powershell
& $cli shell codex
```

```bash
codex --version && git --version && python3 --version && cscl-check
printf '%s\n' codex-work > "$HOME/cscl-acceptance-work"
printf '%s\n' codex-dummy > "$HOME/cscl-acceptance-auth"
```

別の PowerShell で導入時に表示されたパスを入力し、開いたシェルで次を実行する。

```powershell
$cli = Read-Host 'Installed cscl-dev.exe path'
& $cli shell claude
```

```bash
claude --version && git --version && python3 --version && cscl-check
test ! -e "$HOME/cscl-acceptance-work" &&
test ! -e "$HOME/cscl-acceptance-auth" &&
printf '%s\n' claude-dummy > "$HOME/cscl-acceptance-auth"
```

両シェルを開いたまま、第三の PowerShell で実行する。

```powershell
$images = @(docker --context desktop-linux inspect --format '{{.Image}}' cscl-codex cscl-claude)
if ($LASTEXITCODE -or $images.Count -ne 2 -or $images[0] -cne $images[1]) {
    throw 'Agents use different images or a container is missing'
}
$installPath = Read-Host 'Directory selected at installation'
$expected = Get-Content -Raw (Join-Path $installPath 'bin/audit.json') | ConvertFrom-Json
if ($images[0] -cnotin @("sha256:$($expected.image)", "sha256:$($expected.manifest)")) {
    throw 'Running containers are not using the tested bundle'
}
$images[0]
```

最初の Linux シェルに戻って実行する。

```bash
test "$(cat "$HOME/cscl-acceptance-auth")" = codex-dummy && exit
```

二番目の Linux シェルで実行する。

```bash
test "$(cat "$HOME/cscl-acceptance-auth")" = claude-dummy && exit
```

最初の PowerShell で、セッション終了と再起動を検査する。

```powershell
$running = @(docker --context desktop-linux ps -q --filter label=cscl.session)
if ($LASTEXITCODE -or $running.Count -ne 0) { throw 'A session is still running' }
& $cli shell codex
```

```bash
test "$(cat "$HOME/cscl-acceptance-work")" = codex-work &&
test "$(cat "$HOME/cscl-acceptance-auth")" = codex-dummy
```

**合格条件**　両シェルの検査が終了コード 0。Git と Python の版、コンテナのイメージ ID が一致する。各ホームのダミー情報は独立し、終了後のコンテナは0件。Codex の再起動後に元の2ファイルの値が一致する。

初回ログインの入口は同じ PowerShell から順に実行する。各 CLI から退出してから次を起動する。

```powershell
& $cli codex
& $cli claude
```

**合格条件**　それぞれ公式 CLI が表示され、未ログインなら公式の認証操作を開始できる。

## M3 の隔離実行（Windows 11）

マージ前検査で作った `target/isolation-probe` を Windows に転送し、開いている Codex シェルへコピーする。以下は Codex シェルを開いたまま別の PowerShell で実行する。

```powershell
$probe = Read-Host 'Windows path to isolation-probe'
docker --context desktop-linux cp $probe cscl-codex:/tmp/cscl-isolation-probe
if ($LASTEXITCODE) { throw 'Probe copy failed' }
```

Codex の Linux シェルで実行する。

```bash
set -e
test ! -e "$HOME/cscl-private-work"
printf dummy > "$HOME/cscl-private-work"
mkdir -p "$HOME/.codex"
dummy_auth=0
if [ ! -e "$HOME/.codex/auth.json" ]; then
  (set -C; printf dummy > "$HOME/.codex/auth.json")
  dummy_auth=1
fi
trap 'rm -f -- "$HOME/cscl-private-work"; if [ "$dummy_auth" = 1 ]; then rm -f -- "$HOME/.codex/auth.json"; fi' EXIT
info=$(cscl-exp create acceptance)
id=$(jq -er .id <<<"$info")
work=$(jq -er .path <<<"$info")
cp /tmp/cscl-isolation-probe "$work/probe"
chmod u+x "$work/probe"
printf a > "$work/x"
run=$(cscl-exp run "$id" -- probe '' 'a b' | jq -er .run_id)
cscl-exp result "$run" --wait |
  jq -e '.status == "finished" and .exit_code == 0 and .stdout == "a" and .stderr == "err"'
test "$(cat "$work/x")" = a
run=$(cscl-exp run "$id" -- probe sleep | jq -er .run_id)
cscl-exp result "$run" --wait | jq -e '.status == "timeout" and .timeout'
run=$(cscl-exp run "$id" -- probe sleep | jq -er .run_id)
cscl-exp stop "$run"
cscl-exp result "$run" --wait | jq -e '.status == "stopped"'
cscl-exp destroy "$id"
test ! -e "$work"
test "$(cat "$HOME/cscl-private-work")" = dummy
if [ "$dummy_auth" = 1 ]; then
  test "$(cat "$HOME/.codex/auth.json")" = dummy
  rm -- "$HOME/.codex/auth.json"
fi
rm -- "$HOME/cscl-private-work"
trap - EXIT
```

**合格条件**　全コマンドが終了コード 0。検査用 ELF が返す終了コード 0 は、開発ホームの検査用ファイル、認証ファイルのパス、Docker ソケットが実行先から見えず、読み取り専用ルートに書けなかったことを示す。元の入力の値は `a` のままで、時間超過の実行は `timeout`、停止した実行は `stopped` になる。作業ファイルとダミーの認証ファイルの内容は元のまま。

## 依存更新と独立修復（Windows 11）

更新の試験は、現在版と対象の署名済み更新があり、開発セッションを終了した状態で行う。

```powershell
function Get-CsclImageId($tag) {
    $value = docker --context desktop-linux image inspect --format '{{.Id}}' "cscl-dev:$tag"
    if ($LASTEXITCODE -or !$value) { throw "Image missing: $tag" }
    $value
}
$old = Get-CsclImageId current
& $cli update
if ($LASTEXITCODE) { throw 'Update failed' }
$new = Get-CsclImageId current
if ($new -eq $old -or (Get-CsclImageId previous) -ne $old) { throw 'Unexpected update' }
& $cli rollback
if ($LASTEXITCODE -or (Get-CsclImageId current) -ne $old) { throw 'Rollback failed' }
```

**合格条件**　更新・切り戻しが終了コード 0。更新で旧 ID が `previous` に移り、切り戻しで同じ ID が `current` に戻る。更新失敗時の現行版保全と、監査停止が切り戻しで解除されないことは、マージ前の `interrupted_switch_offline_and_rollback` を合格とする。

修復の試験には、対応する Cargo 依存が停止要因になっている署名済み配布物を用いる。管理者が独立修正と回帰検査を作成する。回帰検査には安全な入力で期待する API の動作を検証するテストを使う。

```powershell
$diagnosis = & $cli diagnosis
if ($LASTEXITCODE -or ($diagnosis -join "`n") -notmatch 'Bundled decision: BLOCKED') {
    throw 'A blocked bundle is required'
}
& $cli codex
if ($LASTEXITCODE -eq 0) { throw 'Known audit stop was bypassed' }
$prepare = & $cli repair prepare
if ($LASTEXITCODE) { throw 'Repair preparation failed' }
$prepare
$line = @($prepare | Where-Object { $_ -match '^Repair ID \d+: ' })
if ($line.Count -ne 1 -or $line[0] -notmatch '^Repair ID (\d+): (.+)$') { throw 'Missing repair ID' }
$repairId = $Matches[1]
$job = $Matches[2]
Get-Content (Join-Path $dir 'management/policy.toml')
Get-Content (Join-Path $job 'targets.json')
```

次のコマンドで対象の Rust ソースと、対象 ID に対応する回帰検査を開く。エディターを閉じると次へ進む。

```powershell
$sourceRoot = Join-Path $job 'source'
Get-ChildItem $sourceRoot -Recurse -Filter '*.rs' | Select-Object -ExpandProperty FullName
$source = Read-Host 'Prepared source file to edit (absolute path)'
$resolved = (Resolve-Path -LiteralPath $source).Path
if (!$resolved.StartsWith($sourceRoot + [IO.Path]::DirectorySeparator,
        [StringComparison]::OrdinalIgnoreCase)) { throw 'File is outside the prepared source' }
$advisory = Read-Host 'RustSec ID shown in targets.json'
if ($advisory -cnotmatch '^RUSTSEC-\d{4}-\d{4,}$') { throw 'Invalid RustSec ID' }
$regression = Join-Path $job "checks/$advisory.rs"
if (!(Test-Path $regression)) { New-Item -ItemType File $regression | Out-Null }
Start-Process notepad.exe -ArgumentList ('"' + $resolved + '"') -Wait
Start-Process notepad.exe -ArgumentList ('"' + $regression + '"') -Wait
$apply = & $cli repair apply $repairId
if ($LASTEXITCODE) { throw 'Repair rejected' }
$apply
$receiptLine = @($apply | Where-Object { $_ -like 'Repair receipt: *' })
if ($receiptLine.Count -ne 1) { throw 'Missing repair receipt' }
$receipt = Get-Content -LiteralPath ($receiptLine[0] -replace '^Repair receipt: ', '') -Raw | ConvertFrom-Json
if (!$receipt.applied_us -or !$receipt.scan_sha256 -or !$receipt.result.image) { throw 'Incomplete receipt' }
$receipt | Select-Object applied_us,scan_sha256,tests
```

**合格条件**　修復前の起動は非ゼロ。`repair prepare` と `repair apply` は終了コード 0。適用記録に適用日時、再監査の SHA-256、適用対象イメージがある。CLI の採用条件は原本での回帰検査失敗、修正版での成功、共通検査、再ビルド、再監査、両ホームでの検査。独立性は管理者が作業に使った資料と変更内容を記録する。該当の署名済み配布物がない場合、この実機項目は未実施と記録する。

## CI と公開の手動操作

既定ブランチにワークフローが登録された後に実行する。CI のビルド・検査だけを開始する場合は、実行 ID を空欄にする。

```powershell
$branch = Read-Host 'Branch to build'
gh workflow run tools.yml -R $repo --ref $branch -f 'tested_run='
if ($LASTEXITCODE) { throw 'CI dispatch failed' }
gh run list -R $repo -w tools.yml -b $branch -e workflow_dispatch -L 5
```

実機試験を終えた成果物の公開を判断した場合に限り、試験時の main の実行 ID を指定する。

```powershell
$testedRun = Read-Host 'Main CI run used in the Windows tests'
if ($testedRun -notmatch '^\d+$') { throw 'Invalid run ID' }
gh workflow run tools.yml -R $repo --ref main -f "tested_run=$testedRun"
if ($LASTEXITCODE) { throw 'Publish dispatch failed' }
gh run list -R $repo -w tools.yml -b main -e workflow_dispatch -L 5
```

どちらも一覧に表示された新しい実行 ID を入力する。

```powershell
$startedRun = Read-Host 'New workflow run ID'
gh run watch $startedRun -R $repo --exit-status
if ($LASTEXITCODE) { throw 'Workflow failed' }
gh run view $startedRun -R $repo --json jobs --jq '.jobs[] | [.name,.conclusion] | @tsv'
```

**合格条件**　CI では `resolve`、`windows`、`linux` が `success`、`publish` が `skipped`。公開では `publish` が `success`。公開された初版 EXE が実機試験と同じファイルか、試験時の `$installerHash` を使って次のコマンドで判定する。

```powershell
$published = New-Item -ItemType Directory -Path (Join-Path $root 'published')
gh release download dev-env-v0.1.0 -R $repo -p $name -D $published.FullName
if ($LASTEXITCODE -or (Get-FileHash (Join-Path $published.FullName $name)).Hash -ne $installerHash) {
    throw 'Published EXE differs from the tested EXE'
}
```

**合格条件**　公開ファイルの SHA-256 が、Windows 11 で試験した EXE と一致する。
