# CSCL の開発環境

Windows 11 x64 で Docker Desktop の Linux コンテナと GitHub CLI を使う。
Windows の操作は Rust の `cscl-dev.exe`、実験は Linux 版の `cscl-exp` が担当する。
CSCL 本体、検査、#43 の生成器はイメージ内の Python で動く。

## 初回と PR の試用

1. 管理者が必要に応じて `wsl --install --no-distribution` を実行し、再起動する。
   [Docker Desktop](https://docs.docker.com/desktop/setup/install/windows-install/) と
   [GitHub CLI](https://cli.github.com/) の公式安定版を導入する。
   Docker Desktop の Settings → Resources → Advanced → Disk image location で保存先を選ぶ。
   手動起動にする場合は General のサインイン時起動をオフにする。
2. 通常権限の PowerShell で `gh auth login` を済ませ、Actions の CSCL tools の成功した実行を選ぶ。
   PR のコミット一覧で完全な SHA と照合する。以下の取得先は新規の空ディレクトリを使う。

```powershell
$repo = 'nonsugertea7821/CSCL'
$sha = Read-Host 'Commit SHA (64 hex)'
if ($sha -cnotmatch '^[0-9a-f]{64}$') { throw 'Invalid SHA' }
$run = Read-Host 'CSCL tools run ID'
$dir = "D:\CSCL\trial-$run"
New-Item -ItemType Directory -Path $dir -ErrorAction Stop | Out-Null
gh run download $run -R $repo -n cscl-dev-win-x64 -D $dir
if ($LASTEXITCODE) { throw 'Download failed' }
Set-Location -LiteralPath $dir
gh attestation verify audit.json --repo $repo --signer-workflow "$repo/.github/workflows/tools.yml" --source-digest $sha
if ($LASTEXITCODE) { throw 'Invalid provenance' }
$a = Get-Content audit.json -Raw | ConvertFrom-Json
if ($a.revision -cne $sha) { throw 'Wrong commit' }
if ((Get-FileHash .\cscl-dev.exe -Algorithm SHA256).Hash -ne $a.launcher) { throw 'Invalid launcher' }
docker desktop start
docker --context desktop-linux info --format '{{.OSType}}/{{.Architecture}}'
.\cscl-dev.exe trial $sha
if ($LASTEXITCODE) { throw 'Check audit.json and trial log' }
```

3. `linux/x86_64` または `linux/amd64`、両 CLI の版、既存検査5件、
   両ホームでの `PASS exit42` と最後の `PASS CSCL trial <SHA>` を確認する。
   `trial` は対象 SHA の作業ツリーと一時ホームを使い、検査後に一時ホームと試用タグを解放する。
   `docker --context desktop-linux volume ls --filter name=cscl-trial-` と
   `docker --context desktop-linux ps --filter label=cscl.session` で前後を比較する。
   終了時に他の利用者やコンテナの状況を確認し、必要に応じて `docker desktop stop` を実行する。

## 通常利用

管理者が main で `CSCL_PUBLISH=true` を有効化すると、署名後の配布先は GitHub Releases の
`cscl-dev` になる。通常版は `gh release download cscl-dev -R nonsugertea7821/CSCL -D D:\CSCL\bin`
で取得し、上の検証に `--source-ref refs/heads/main` を加える。起動前に Docker Desktop を手動で起動する。

```powershell
$cli = 'D:\CSCL\bin\cscl-dev.exe'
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
- `verify` は共通検査を実行する。`test-recovery SHA` は一時ホームで追試する。
  `restore codex SHA`、`restore claude SHA`、`restore all SHA` は新規ホームを検証して参照先を更新し、旧ホームを保持する。
- `clean` は試用タグを表示し、対象ごとに REMOVE の入力を求める。
- 任意の端末管理スクリプトは同じ SHA の `dev/windows/option` から内容を確認して
  `bin\windows\option` に配置する。`Path.ps1` はユーザー PATH、`Register.ps1` は再起動後の初回サインイン更新を登録する。
  解除はそれぞれ `-Remove` を付ける。`Start.ps1 codex` は Desktop の開始と終了も管理する。
  `Update.ps1` は WSL、Desktop、CSCL の順に更新する。

## 実験

開発シェルで `cscl-replay` を実行すると #43 の ELF を生成し、ハッシュと終了コードを照合する。

```bash
info=$(cscl-exp create example)
id=$(jq -r .id <<<"$info")
work=$(jq -r .path <<<"$info")
cscl-replay --generate | base64 -d > "$work/program"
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

Git には依存先と互換範囲を保存する。クリーンな dev で `python3 ci/resolve.py` を実行し、
公式の crates.io と npm で公開後168時間経過した版から依存を解決する。
両 OS で同じ Cargo.lock を使い、`cargo test --locked` と `cargo build --release --locked` を実行する。
Linux では GitHub CLI の認証後に `bash ci/github-cli.sh` で公式 deb の公開時刻と SHA-256 を照合し、`target/release/cscl-exp` を dev 直下へコピーし、`docker build -t cscl-dev:trial-ci .` を行う。
`PATH="$PWD/target/release:$PATH" python3 tests/test_experiment.py` で隔離試験を行う。
CI が署名する audit.json に両ロックとイメージ、ランチャーの SHA-256 を記録する。
Critical、High、深刻度の欠落は起動停止とする。保留期間中も脆弱性情報は取得時に評価する。
168時間の対象は Cargo と npm の依存ツリー、イメージ内の GitHub CLI。Ubuntu と Node.js は LTS、Rust は指定した公式 stable、
両エージェント、Docker Desktop、WSL、GitHub CLI は公式安定版を使う。

main のワークフローは互換範囲を超える直接依存の候補を実行概要に記録する。
自動 PR は既定でオフ。利用者が管理するリポジトリの Actions で PR 作成を許可し、
変数 `CSCL_AUTO_PR` にそのリポジトリの `owner/name` を設定すると、同じ差分につき1件のドラフトを作成する。
