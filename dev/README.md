# CSCL の開発環境

Windows 11 x64 で Docker Desktop の Linux コンテナと GitHub CLI を使う。
Windows の操作は Rust の `cscl-dev.exe`、実験は Linux 版の `cscl-exp` が担当する。
開発環境の依存解決、監査、配布、変更ファイルの判定、隔離試験は Rust で実装する。
イメージ内の Python と PyYAML は CSCL 本体と既存検査器の実行に使う。
`cscl-check` は既存の5件、`cscl-exp gate` は変更した ADR・実験結果・Lean の既存検査器を呼び出す。

## 初回導入（INS-01、INS-02、RST-02）

1. 管理者が必要に応じて `wsl --install --no-distribution` を実行し、再起動する。
   [Docker Desktop](https://docs.docker.com/desktop/setup/install/windows-install/) と
   [GitHub CLI](https://cli.github.com/) の公式安定版を導入する。
   Docker Desktop の Settings → Resources → Advanced → Disk image location で保存先を選ぶ。
   手動起動にする場合は General のサインイン時起動をオフにする。
2. GitHub CLI で `gh auth login` を済ませる。初版の**公開前**は、レビュー済み main の
   [CSCL tools](https://github.com/nonsugertea7821/CSCL/actions/workflows/tools.yml) で
   windows、linux、sign、install-test が成功した実行を選ぶ。URL の `/runs/` 直後の数字が実行 ID。
   対象コミットの完全な SHA を main の履歴と照合する。publish はスキップでよい。
   **公開後**は [Releases](https://github.com/nonsugertea7821/CSCL/releases) の
   `dev-env-v0.1.0` が指す SHA を使う。どちらも同じ EXE と同じ導入・起動コマンドを使う。
3. 通常権限の PowerShell で以下を実行する。D ドライブは利用者が管理するドライブに読み替える。導入先には新しいパスを指定する。

```powershell
$repo = 'nonsugertea7821/CSCL'
$sha = Read-Host 'Commit SHA (64 hex)'
if ($sha -cnotmatch '^[0-9a-f]{64}$') { throw 'Invalid SHA' }
$name = 'CSCL-dev-env-Installer-v0.1.0-windows-x64.exe'
$download = Join-Path 'D:\CSCL' ([guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $download -ErrorAction Stop | Out-Null
$dir = 'D:\CSCL\CSCL dev'
$runId = Read-Host 'Actions run ID (press Enter for published release)'
if ($runId) {
    if ($runId -notmatch '^[0-9]+$') { throw 'Invalid run ID' }
    $run = gh api "repos/$repo/actions/runs/$runId" | ConvertFrom-Json
    if ($LASTEXITCODE -or $run.path -cne '.github/workflows/tools.yml' -or
        $run.head_branch -cne 'main' -or $run.head_sha -cne $sha -or
        $run.conclusion -cne 'success') { throw 'Check workflow, main SHA and result' }
    $jobs = gh api "repos/$repo/actions/runs/$runId/jobs" | ConvertFrom-Json
    if ($LASTEXITCODE) { throw 'Cannot read jobs' }
    foreach ($job in 'windows','linux','sign','install-test') {
        if (!($jobs.jobs | Where-Object { $_.name -ceq $job -and $_.conclusion -ceq 'success' })) {
            throw "Missing successful job $job"
        }
    }
    gh run download $runId -R $repo -n cscl-dev-win-x64 -D $download
} else {
    gh release download dev-env-v0.1.0 -R $repo -p $name -D $download
}
if ($LASTEXITCODE) { throw 'Download failed' }
$exe = Join-Path $download $name
$verify = @('attestation','verify',$exe,'--repo',$repo,'--signer-workflow',"$repo/.github/workflows/tools.yml",'--source-digest',$sha)
$verify += @('--source-ref','refs/heads/main')
gh @verify
if ($LASTEXITCODE) { throw 'Invalid provenance' }
$exeHash = (Get-FileHash $exe -Algorithm SHA256 -ErrorAction Stop).Hash
& $exe --install $sha $dir
if ($LASTEXITCODE) { throw 'Install failed' }
$cli = Join-Path $dir 'bin\cscl-dev.exe'
$auditHash = (Get-FileHash (Join-Path $dir 'bin/audit.json') -Algorithm SHA256 -ErrorAction Stop).Hash
[pscustomobject]@{ Run=$runId; Commit=$sha; Installer=$exeHash; Audit=$auditHash } | Format-List
& $cli diagnosis
if ($LASTEXITCODE) { throw 'Diagnosis failed' }
```

4. GitHub のビルド来歴で EXE のハッシュ・配布元・ワークフロー・ソース SHA を確認してから実行する。
   Windows の Authenticode 署名は別の仕組み。インストーラーはユーザー権限で動作し、同梱ファイルの
   ハッシュと監査記録を照合してから新規フォルダーへ切り替える。既存の導入先を保持する。
5. `diagnosis` は Docker の停止中でも同梱版の監査結果を表示する。`BLOCKED` の場合は
   下の管理作業へ進む。`ALLOW` の場合は手動で Docker Desktop を起動する。

## Windows 11 実機受け入れ試験

初版公開前は、既存の CSCL 管理記録と Docker 資源のない Windows 11 x64 端末を使う。
導入先の変更だけでは Docker タグや利用者ごとの管理記録を分離できない。
更新用の `cscl-dev` Release が存在しないときは監査取得の警告が出る。
初回は main の同梱監査記録の来歴、ロック、イメージとランチャーを照合して起動する。
2回目以降は直近の監査判定を維持する。署名異常、ハッシュ不一致、既知の停止は要調査。

各項目で実行 ID、監査記録の SHA-256、日時、Windows・WSL・Docker Desktop・gh の版、対象 SHA、EXE の SHA-256、
コマンドと終了コード、期待値と実測値を記録する。認証情報は記録しない。
異常系と更新・切り戻しには、日常の Docker 資源を共有しない専用端末を使う。

1. **導入の保全**　導入前後でユーザー PATH とログオン設定を比較する。管理用の
   `management/AGENTS.md` と `management/CLAUDE.md` を確認する。
   上の検証で SHA を別コミットに変えた場合と、複製した EXE の末尾に1バイト追加した場合は、
   `gh attestation verify` が失敗することを確認し、実行を中止する。
   検証済みの元の EXE で同じ導入先を再指定すると導入が失敗し、既存ファイルのハッシュが保たれる。
2. **起動と分離（DEV-01〜03、05〜08）**　Docker Desktop の起動後に次を実行する。
   接続先が Linux x86-64 であることを確認する。別の PowerShell でも同じフルパスで
   `shell claude` を開く。

```powershell
docker --context desktop-linux info --format '{{.OSType}}/{{.Architecture}}'
if ($LASTEXITCODE) { throw 'Check Docker Desktop' }
& $cli shell codex
```

両シェルで `git rev-parse HEAD`、`git --version`、`python3 --version`、
`codex --version`、`claude --version`、`cscl-check` を実行し、版と検査5件の成功を記録する。
Windows で `docker --context desktop-linux inspect --format '{{.Image}}' cscl-codex cscl-claude`
の2値が一致し、起動時の監査記録の設定またはマニフェストの ID に対応することを確認する。
Codex 側で次を実行する。

```bash
file=$(mktemp "$HOME/cscl-check.XXXXXXXX")
echo codex > "$file"
sha256sum "$file"
```

Claude 側で、Codex が表示したパスを使って `test ! -e パス` を実行し、終了コード 0 を確認する。Codex 側で `exit` 後も
Claude 側で `cscl-check` が通ることを確認して終了する。新しい端末から Codex のシェルを再度開き、
同じファイルの SHA-256 を比較する。両シェル終了後に `& $cli status` で専用セッションの終了を確認する。
`& $cli codex` と `& $cli claude` で各公式 CLI が起動し、初回認証後は各ホームを再利用できることを確認する。

3. **復旧（REP-01、DEV-13）**　セッションを終了し、以下を実行する。
   両ホームで指定 SHA と既存検査5件を確認した後に `PASS CSCL test-recovery` と SHA が表示される。
   続いて存在しない64桁の SHA で失敗を確認する。各回の前後で一時ボリューム一覧と
   永続ホームの確認ファイルのハッシュが同じになることを確認する。

```powershell
docker --context desktop-linux volume ls --filter name=cscl-disposable-
& $cli test-recovery $sha
if ($LASTEXITCODE) { throw 'Recovery failed' }
& $cli test-recovery ('0' * 64)
if (!$LASTEXITCODE) { throw 'Unexpected success' }
docker --context desktop-linux volume ls --filter name=cscl-disposable-
```

4. **更新と切り戻し（REP-06a、AUD-10）**　別の署名済み更新が公開されたら
   `& $cli status` で現在の ID を記録し、`& $cli update` 後に
   `docker --context desktop-linux image ls --no-trunc cscl-dev` で旧版が previous、
   新版が current になったことを確認する。`& $cli rollback` 後に旧版が current に戻り、
   再起動時に監査判定が適用されることと、確認ファイルの保全を確認する。
   旧版または新版がない場合は未実施と記録する。
5. **停止と修復（FIX-01〜03）**　停止対象がある場合は両 CLI と shell の起動停止を確認する。
   下記の管理作業で対象外の依存や回帰試験の失敗があれば停止を維持する。
   適用成功時は受領記録と実際のイメージ ID、両ホームの再起動を確認する。
   公式修正版への更新後にも修復履歴が残ることを確認する。

## 管理作業

ホスト側の管理エージェントは任意。人が `Set-Location (Join-Path $dir 'management')` を実行し、
`codex` または `claude` を開いて作業を依頼する。配布時に `management/*.md.in` を
`AGENTS.md` と `CLAUDE.md` に展開する。ポリシーは `management/policy.toml`、
利用者の設定は `config/settings.json`、依存の修復に使う管理ソースは `repair/`、
ローカルの修正は `patches/` に置く。開発セッションは人が別の端末で開始する。

### ローカルでの修復

人が管理用ディレクトリでホスト側エージェントに「診断して、信頼済みの旧版から独立に修正し、検証まで進めて」と依頼する。適用も依頼に含める。Docker Desktop と GitHub CLI を使う。

1. `cscl-dev repair prepare` はインストーラー同梱の監査記録の署名、ロック、ソース資材を照合する。対象は起動を止めた RustSec ID に対応する Cargo 依存。公式レジストリで168時間を経た版を固定したロックから、該当する crate の SHA-256 を照合し、`patches/<ID>/source/` に展開する。
2. 管理エージェントは旧版と脆弱性情報から独立に修正を作る。保留中の公式ソースや差分は取得・参照・転用を禁止する。既存の `src/**/*.rs` を編集し、各 ID の `checks/<RustSec ID>.rs` に `#[test] fn regression()` を作る。影響する API の期待動作を検査する。具体的な手順は管理用 CLAUDE.md に記載する。
3. `cscl-dev repair apply <ID>` は原本を照合し、変更ファイルだけを抽出する。ネットワークを切った Docker ビルドで同じテストが原本で失敗し、修正後に成功すること、共通の Rust テスト、Linux と Windows x64 GNU のビルド、ロックの一致を検査する。テストコードと配布用バイナリのビルド段階を分離する。
4. 別コンテナで署名対象の cargo-audit を使い、元のレジストリ上の版で再監査する。ローカル修正後も元の版には同じ警告が出る。停止対象の ID・依存先・版の集合が一致し、各回帰試験と両ホームの確認が成功した場合に、検証した生成物だけに修正済みの判定を適用する。ほかの停止要因、検査失敗、対象変更時は採用を停止する。
5. `patches/<ID>/attempt-*/` に差分、検査、再監査結果と `receipt.json` を保存する。検査を通過した生成物をローカルに適用し、署名と監査・検証を通過した公式更新で切り替える。履歴は端末に残る。

CLI が機械的に確認するのは入力の一致、変更範囲、各検査の結果と生成物の対応。修正の独立性とテストが脆弱性の原因を捉えているかは、管理エージェントが作業手順と修正根拠を報告する。対象は同梱版の Cargo 依存のうち、各クレートの対象版が一つで、既存のソースとテスト用依存で修正・検証できる場合に限る。

## 通常利用

公開担当者は実機試験の記録を確認してから `CSCL_PUBLISH=true` の設定下で
CSCL tools の Run workflow を main から実行する。`tested_run`、`installer_sha256`、
`audit_sha256` に上で記録した Run、Installer、Audit を指定する。
実行 ID を空欄にするとビルドと検査だけを行う。公開時は指定した実行の成果物を使い、
main の SHA が変わった場合や成果物が失効した場合は新しい実行で実機試験をやり直す。
`dev-env-v0.1.0` は版ごとのインストーラー、`cscl-dev` は起動前の監査・更新データの配布先。
管理機構を更新するときは Cargo.toml の版を更新して新しいタグを使う。
Docker Desktop は手動で起動する。

```powershell
$cli = 'D:\CSCL\CSCL dev\bin\cscl-dev.exe'
& $cli doctor
& $cli codex
& $cli claude
& $cli shell codex
& $cli status
& $cli logs codex
& $cli stop claude
```

初回は専用の Docker ボリュームに clone し、公式 CLI で認証する。並行作業は別ウィンドウで行う。
各ホームのトークンは平文の秘密情報として扱う。Docker 管理権限と各ホーム内のコードに注意する。
保存時の暗号化には仮想ディスクを置くドライブの BitLocker 等を使う。
作業の区切りでブランチに push し、issue に SHA を残す。終了時のログと差分は専用ホームに保存する。

- `update` は署名・ハッシュ・イメージを確認して切り替える。`rollback` は previous に戻す。
  監査結果とホームの対応表は利用者の `%LOCALAPPDATA%\CSCL` に置く。接続失敗時は前回の停止判定を維持する。
- `verify` は共通検査を実行する。`test-recovery SHA` は一時ホームで復旧を検証する。
  `restore codex SHA`、`restore claude SHA`、`restore all SHA` は新規ホームを検証して参照先を更新し、旧ホームを保持する。
- `clean` は一時タグを表示し、対象ごとに REMOVE の入力を求める。
- 任意の端末管理スクリプトは`bin\windows\option` に同梱する。内容を確認して使う。`Path.ps1` はユーザー PATH、`Register.ps1` は再起動後の初回サインイン更新を登録する。
  解除はそれぞれ `-Remove` を付ける。`Start.ps1 codex` は Desktop の開始と終了も管理する。
  `Update.ps1` は WSL、Desktop、CSCL の順に更新する。

## 実験

開発シェルで Linux x86-64 用の ELF ファイルのパスを `PROGRAM` に設定し、次を実行する。

```bash
info=$(cscl-exp create example)
id=$(jq -r .id <<<"$info")
work=$(jq -r .path <<<"$info")
cp -- "${PROGRAM:?ELF path required}" "$work/program"
run=$(cscl-exp run "$id" -- program | jq -r .run_id)
cscl-exp result "$run" --wait
cscl-exp destroy "$id"
```

`run` の `--stdin` は標準入力、`--take RUN PATH...` は前回の変更を指定する。
`stop RUN` は中断、`reset ID` は入力の初期化を行う。
人は開発セッション中に `cscl-dev experiment list`、`inspect ID`、`stop RUN`、`destroy ID` を使う。
専用実行先は毎回新しく作る。一般ユーザー、ネットワーク none、読み取り専用ルート、
tmpfs 16 MiB、1 CPU、256 MiB、32プロセス、入力合計8 MiB、出力各1 MiB、子プロセス5秒を上限とする。
開発シェルからの直接実行は開発ホームの権限を持つ。生成物は専用経路で扱う。

## ビルドと監査

Git には依存先と互換範囲を保存する。Linux のクリーンな dev で `mkdir -p target && rustc --edition 2021 ci/resolve.rs -o target/resolve && target/resolve` を実行し、
公式の crates.io と npm で公開後168時間経過した版から依存を解決する。
両 OS で同じ Cargo.lock を使い、`cargo test --locked` と `cargo build --release --locked` を実行する。
Linux では GitHub CLI の認証後に `bash ci/github-cli.sh` で公式 deb の公開時刻と SHA-256 を照合し、`target/release/cscl-exp` を dev 直下へコピーし、`docker build -t cscl-dev:staging .` を行う。
`cargo test --locked --bin cscl-dev -- --ignored isolated_runner --nocapture` で隔離試験を行う。
CI はテスト用 Rust プログラムで引数、入出力、終了コード、シグナル、時間制限を検証する。
CI が署名する audit.json に両ロックとイメージアーカイブ、ランチャーの SHA-256 を記録する。
CI はアーカイブ内の OCI マニフェストとその参照先の設定ファイルを照合し、両方の SHA-256 を
署名対象に含める。起動時は Docker が返す ID をこの二つと照合する。
Critical、High、深刻度の欠落は起動停止とする。保留期間中も脆弱性情報は取得時に評価する。
168時間の対象は Cargo と npm の依存ツリー、イメージ内の GitHub CLI。Ubuntu と Node.js は LTS、Rust は指定した公式 stable、
両エージェント、Docker Desktop、WSL、GitHub CLI は公式安定版を使う。

main のワークフローは互換範囲を超える直接依存の候補を実行概要に記録する。
自動 PR は既定でオフ。利用者が管理するリポジトリの Actions で PR 作成を許可し、
変数 `CSCL_AUTO_PR` にそのリポジトリの `owner/name` を設定すると、同じ差分につき1件のドラフトを作成する。
