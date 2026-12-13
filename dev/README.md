# CSCL の開発環境

Windows 11 x64 で Docker Desktop の Linux コンテナと GitHub CLI を使う。
Windows の操作は Rust の `cscl-dev.exe`、実験は Linux 版の `cscl-exp` が担当する。
開発環境の依存解決、監査、配布、変更ファイルの判定、隔離試験は Rust で実装する。
イメージ内の Python と PyYAML は CSCL 本体と既存検査器の実行に使う。
`cscl-check` は既存の5件、`cscl-exp gate` は変更した ADR・実験結果・Lean の既存検査器を呼び出す。

## 初回と PR の試用

1. 管理者が必要に応じて `wsl --install --no-distribution` を実行し、再起動する。
   [Docker Desktop](https://docs.docker.com/desktop/setup/install/windows-install/) と
   [GitHub CLI](https://cli.github.com/) の公式安定版を導入する。
   Docker Desktop の Settings → Resources → Advanced → Disk image location で保存先を選ぶ。
   手動起動にする場合は General のサインイン時起動をオフにする。
2. GitHub CLI で `gh auth login` を済ませる。通常版は [Releases](https://github.com/nonsugertea7821/CSCL/releases) の `dev-env-v0.1.0`、試用版は Actions の CSCL tools から、Windows と Linux の検査、署名、install-test の成功を確認する。タグまたは PR のコミット一覧から64桁の SHA を確認する。
3. 通常権限の PowerShell で取得先と導入先を選ぶ。以下は PR 試用の例。通常版は `$trial = $false` に変更する。導入先には新しいパスを指定する。

```powershell
$trial = $true
$repo = 'nonsugertea7821/CSCL'
$sha = Read-Host 'Commit SHA (64 hex)'
if ($sha -cnotmatch '^[0-9a-f]{64}$') { throw 'Invalid SHA' }
$name = 'CSCL-dev-env-Installer-v0.1.0-windows-x64.exe'
$download = Join-Path 'D:\CSCL' ([guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $download -ErrorAction Stop | Out-Null
if ($trial) {
    $run = Read-Host 'CSCL tools run ID'
    $dir = Join-Path $download 'PR 試用'
    gh run download $run -R $repo -n cscl-dev-win-x64 -D $download
} else {
    $dir = 'D:\CSCL\installed'
    gh release download dev-env-v0.1.0 -R $repo -p $name -D $download
}
if ($LASTEXITCODE) { throw 'Download failed' }
$exe = Join-Path $download $name
$verify = @('attestation','verify',$exe,'--repo',$repo,'--signer-workflow',"$repo/.github/workflows/tools.yml",'--source-digest',$sha)
if (!$trial) { $verify += @('--source-ref','refs/heads/main') }
gh @verify
if ($LASTEXITCODE) { throw 'Invalid provenance' }
$mode = if ($trial) { '--trial' } else { '--install' }
& $exe $mode $sha $dir
if ($LASTEXITCODE) { throw 'Install failed' }
$cli = Join-Path $dir 'bin\cscl-dev.exe'
& $cli diagnosis
```

4. GitHub のビルド来歴で EXE のハッシュ・配布元・ワークフロー・ソース SHA を確認してから実行する。
   Windows の Authenticode 署名は別の仕組み。インストーラーはユーザー権限で動作し、同梱ファイルの
   ハッシュと監査記録を照合してから新規フォルダーへ切り替える。既存の導入先を保持する。
5. `diagnosis` は Docker の停止中でも同梱版の監査結果を表示する。`BLOCKED` の場合は
   下の管理作業へ進む。`ALLOW` の場合は手動で Docker Desktop を起動する。PR 試用では次を実行する。

```powershell
docker desktop start
docker --context desktop-linux info --format '{{.OSType}}/{{.Architecture}}'
if ($LASTEXITCODE) { throw 'Check Docker Desktop' }
& $cli trial $sha
if ($LASTEXITCODE) { throw 'Check audit.json and trial log' }
```

6. `linux/x86_64` または `linux/amd64`、両 CLI の版、両ホームの既存検査5件、
   `PASS CSCL trial <SHA>` を確認する。試用前後で
   `docker --context desktop-linux volume ls --filter name=cscl-trial-` と
   `docker --context desktop-linux ps --filter label=cscl.session` を比較する。
   試用専用のボリュームとコンテナは終了時に解放する。他プロジェクトの利用状況に応じて
   `docker desktop stop` を実行する。

## 管理作業

ホスト側の管理エージェントは任意。人が `Set-Location (Join-Path $dir 'management')` を実行し、
`codex` または `claude` を開いて作業を依頼する。配布時に `management/*.md.in` を
`AGENTS.md` と `CLAUDE.md` に展開する。ポリシーは `management/policy.toml`、
利用者の設定は `config/settings.json`、依存の修復に使う管理ソースは `repair/`、
ローカルの修正は `patches/` に置く。開発セッションは人が別の端末で開始する。

### ローカルでの修復

人が管理エージェントに修復を依頼するか、自分で `& $cli repair` を実行する。
Docker Desktop と GitHub CLI が必要。対象は署名を検証したインストーラーの同梱版。
今回の対象は `serde_json 1.0.154` の RUSTSEC-2026-0649、0650、0659。
ほかの停止要因がある場合は診断に戻る。公式リリースの採用には168時間の保留を適用する。
この操作では既存の版に [修正1](https://github.com/serde-rs/json/commit/54ccea4805ddc0fc7b9749189cc408c0f5081913)
と [修正2](https://github.com/serde-rs/json/commit/4cfdc2837fdaee3028d413e767c1f30e08e8f05a) のソース差分を適用する。

- 管理 CLI は署名に結び付いたソースと検査器、依存ロック、公式配布元の差分をハッシュで照合する。
- 専用の Docker ビルドで依存資材を取得し、通信を切った工程で元の crate と修正後の4ファイルを検証する。
  Rust のテスト後に Linux 版と Windows x64 GNU 版を生成し、両エージェントの一時ホームで指定コミットと共通検査の結果を確認する。
- 成功時は `patches/serde_json-*/receipt.json` に変更前後のハッシュと検証記録を残す。
  PR 試用版は検証と記録で終了する。通常版は現在の監査と対象の一致を確認して切り替える。
  次の起動時に公式版が検査を通ると通常の更新経路で復帰する。
- 別の依存先や差分には対象固有の検証方法を管理機構に追加する。個人の修復結果は端末内に保持する。
  Windows の管理エージェントには管理用指示書の参照とパッチ作業に必要な範囲の権限だけを付与する。

## 通常利用

リポジトリで `CSCL_PUBLISH=true` を設定すると main の検証後に初版を発行する。
`dev-env-v0.1.0` は版ごとのインストーラー、`cscl-dev` は起動前の監査・更新データの配布先。
管理機構を更新するときは Cargo.toml の版を更新して新しいタグを使う。
Docker Desktop は手動で起動する。

```powershell
$cli = 'D:\CSCL\installed\bin\cscl-dev.exe'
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
- `clean` は試用タグを表示し、対象ごとに REMOVE の入力を求める。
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
Linux では GitHub CLI の認証後に `bash ci/github-cli.sh` で公式 deb の公開時刻と SHA-256 を照合し、`target/release/cscl-exp` を dev 直下へコピーし、`docker build -t cscl-dev:trial-ci .` を行う。
`cargo test --locked --bin cscl-dev -- --ignored isolated_runner --nocapture` で隔離試験を行う。
CI はテスト用 Rust プログラムで引数、入出力、終了コード、シグナル、時間制限を検証する。
CI が署名する audit.json に両ロックとイメージ、ランチャーの SHA-256 を記録する。
Critical、High、深刻度の欠落は起動停止とする。保留期間中も脆弱性情報は取得時に評価する。
168時間の対象は Cargo と npm の依存ツリー、イメージ内の GitHub CLI。Ubuntu と Node.js は LTS、Rust は指定した公式 stable、
両エージェント、Docker Desktop、WSL、GitHub CLI は公式安定版を使う。

main のワークフローは互換範囲を超える直接依存の候補を実行概要に記録する。
自動 PR は既定でオフ。利用者が管理するリポジトリの Actions で PR 作成を許可し、
変数 `CSCL_AUTO_PR` にそのリポジトリの `owner/name` を設定すると、同じ差分につき1件のドラフトを作成する。
