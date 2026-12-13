# Windows 11 x64 で CSCL を開発する

通常の手順では、開発者が起動した Docker Desktop の Linux コンテナ環境（`desktop-linux`）を使う。CSCL が操作するのは専用のイメージ、コンテナ、ボリュームとローカルの作業状態。WSL と Docker Desktop の管理は開発者が行う。

| 操作 | 標準のコマンド | 端末管理も行う場合（任意） |
|---|---|---|
| 初回構築・更新 | `windows\Update.ps1` | `windows\option\Update.ps1` |
| 開発シェルを開く | `windows\Start.ps1 codex` | `windows\option\Start.ps1 codex` |
| シェルで `exit` | 対象の開発コンテナを終了 | 最後のシェル終了時に条件を満たせば Desktop も終了 |
| サインイン時の更新 | 開発者が更新時期を管理 | `windows\option\Register.ps1` で登録 |

## 1. 初回の準備

Windows 11 x64、WSL 2、Docker Desktop（Linux コンテナ）、Windows PowerShell 5.1 を使う。Windows 側の Git、Python、Node.js は任意。公開リポジトリの試用は GitHub、Claude、Codex へのログイン前に行える。

1. [Microsoft の手順](https://learn.microsoft.com/windows/wsl/install)に沿って仮想化を有効にする。WSL の新規導入時は管理者の PowerShell で `wsl --install --no-distribution` を実行し、Windows を再起動する。
2. [Docker 公式の Windows 向け手順](https://docs.docker.com/desktop/setup/install/windows-install/)から x86_64 版を取得し、WSL 2 バックエンドで導入する。初回起動時に利用条件と対応する Windows ビルドを確認する。日常利用の端末では Settings → General のログイン時自動起動をオフにできる。
3. 初回は Docker Desktop の画面で利用条件を確認する。通常権限の Windows PowerShell を開き直し、`docker desktop status` で状態を確認する。停止中は `docker desktop start` またはスタートメニューから手動で起動する。起動後に次を実行する。

```powershell
wsl --version
docker --context desktop-linux info --format '{{.OSType}}/{{.Architecture}}'
docker --context desktop-linux system df
```

2行目の期待値は `linux/x86_64` または `linux/amd64`。接続エラーの場合は Docker Desktop の起動完了と Linux コンテナへの切り替えを確認する。ビルドには外部通信と Docker のデータ領域の空き容量が必要になる。

## 2. GitHub から取得する

| 目的 | 取得するコミット | 次の手順 |
|---|---|---|
| マージ前にレビューする | PR の **Commits** で最後のコミットを開き、完全な SHA をコピーする | 3 の試用 |
| マージ後に開発する | main の **Commits** からレビュー済みのコミットの完全な SHA をコピーする | 4 の通常導入 |

CSCL は SHA-256 形式で、完全な SHA は小文字の16進数64桁。GitHub のコミット画面でリポジトリ名と差分を確認する。次のコードは ZIP の取得と展開だけを行う。PowerShell に貼り付け、入力欄に SHA を入れる。

```powershell
$sha = (Read-Host 'CSCL commit SHA').Trim()
if ($sha -cnotmatch '^[0-9a-f]{64}$') { throw 'Expected the full commit SHA' }
$dir = Join-Path $env:TEMP ("cscl-" + [guid]::NewGuid().ToString('N').Substring(0,8))
New-Item -ItemType Directory -Path $dir -ErrorAction Stop | Out-Null
$zip = Join-Path $dir 'source.zip'
Invoke-WebRequest -UseBasicParsing -Uri "https://github.com/nonsugertea7821/CSCL/archive/$sha.zip" -OutFile $zip -ErrorAction Stop
Expand-Archive -LiteralPath $zip -DestinationPath $dir -ErrorAction Stop
Set-Location -LiteralPath (Join-Path $dir "CSCL-$sha\dev") -ErrorAction Stop
Get-Location
Get-ChildItem -Force
```

ブラウザーから同じ ZIP を取得した場合は「すべて展開」を選ぶ。任意のドライブで書き込める短いパス（例 `D:\CSCL`）を展開先にする。Docker Desktop のデータ保存先は全プロジェクト共通の別設定。展開してできた `CSCL-<完全なSHA>\dev` で PowerShell を開く。どちらの手順でも、ここからは `dev` が作業ディレクトリ。隠しファイル `.dockerignore`、`Dockerfile`、`windows`、`tests` を確認する。

## 3. マージ前の試用

まず PR の Files changed で Windows 側のスクリプトと Dockerfile、シェルスクリプトの内容を確認する。Windows が「デジタル署名されていません」と表示したときは、次のコマンドで内容を表示して対象コミットと照合する。

```powershell
Get-Content -LiteralPath .\windows\Test-Pr.ps1
```

配布元と内容を確認し、信頼する場合に限り `Unblock-File -LiteralPath .\windows\Test-Pr.ps1` でこのファイルのブロックを解除する。通常導入でも対象ごとに同じ手順で確認する。組織の署名要件がある場合はその方針に従う。

次のコマンドで試用する。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Test-Pr.ps1
```

- GitHub の ZIP が作る親フォルダー名から SHA を読み、展開した dev で試用専用イメージをビルドする。コンテナ内で公開リポジトリを clone し、指定 SHA をチェックアウトして HEAD と照合する。対象は PR の先端コミット。マージ後の検査は main の SHA で実行する。
- **成功の目印**は両 CLI の版、CSCL の検査5件（通常の型検査、世界の対称性、層別化、限界の記述、sig_class 構成の型検査）、最後の `PASS CSCL trial <完全なSHA>`。この試験はビルドと検査が対象。エージェントの認証、永続化、任意の端末管理は別に確認する。
- 通常の `current` と `candidate`、開発ボリューム、ログオン設定は元の状態を保つ。コンテナと試用タグは終了時に削除する。Docker のベースイメージとビルドキャッシュは残る。強制終了時は `docker --context desktop-linux image ls cscl-dev` で冒頭に表示された `trial-…` タグを照合し、そのタグだけを整理する。
- 試用後は別のディレクトリへ移り、今回作った一時フォルダー（上記の `$dir`）を削除できる。他プロジェクトも含めて Docker の利用を終えたら `docker desktop stop` で終了できる。
- エラー時は SHA、Windows と Docker の版、失敗したコマンド、最初のエラーを記録する。PR に共有する前に個人情報・資格情報を取り除く。SHA の取得エラーは PR の最新コミットと ZIP の再確認、容量エラーは Docker のディスク使用量の確認から始める。

### 追加試験：ホームの永続化と分離

初回から次のコマンドを選ぶと、上の検査と永続化試験を1回のビルドで実行できる。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Test-Pr.ps1 -Persistence
```

Docker が新規に割り当てたボリュームを各エージェントの `/home/ubuntu` にマウントする。各 clone で対象 SHA に移動し、作業ツリーにそれぞれの名前を書き込む。コンテナを作り直して同じボリュームを接続し、HEAD、名前、各 CLI の起動を確認する。試用ボリューム2個の削除後に `PASS CSCL persistence`、続いて試用タグの削除後に `PASS CSCL trial <完全なSHA>` と出る。認証と通常の Start.ps1 の動作は通常導入で確認する。

強制終了時は `docker --context desktop-linux volume ls --filter label=cscl.trial` の結果を今回の `Temporary home` の ID と照合する。対象を確認したうえで、今回の ID ごとに `docker --context desktop-linux volume rm <ID>` を実行する。

Codex の `failed to clean up stale arg0 temp dirs` 警告が出た場合は、最初の検査と再起動後のどちらで出たかを CLI の版と一緒に記録する。ビルド時の Codex の作業領域は専用の tmpfs に置き、実行時のホームを新規に初期化できるようにしている。

## 4. マージ後の通常導入と更新

2 で main のレビュー済みコミットを取得し、展開先の `dev` 一式を隠しファイルごと自分専用の常設ディレクトリ（例 `%LOCALAPPDATA%\CSCL\dev`）にコピーする。更新時は新しい版を別のディレクトリに展開し、既存のログオン登録を使っている場合は登録先も確認する。

CSCL のシェルを閉じ、常設の `dev` で通常権限の PowerShell から次を実行する。初回構築と手動更新に同じコマンドを使う。検査対象は実行時の公開 main。成功時に `cscl-dev:current` のイメージ ID が表示される。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Update.ps1
```

## 5. 開発

別々の PowerShell でそれぞれ起動する。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Start.ps1 codex
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Start.ps1 claude
```

初回だけ各ホームの CSCL に clone する。Git の SHA-256 形式を確認し、改行変換をオフにする。作業中の変更は再起動後も残る。作業開始時に各シェルで `git fetch origin` と `git status -sb` で状態を確認する。main から別々のブランチを作る。単独で5件の検査を実行するコマンドは `cscl-check`。

各シェルで本人が認証する。Codex は `codex login --device-auth` の後に `codex`、Claude Code は `claude`。必要に応じて `gh auth login --web` と `gh auth setup-git` を使う。ログイン情報もそれぞれの Docker ボリューム（cscl-codex-home、cscl-claude-home）に残る。Docker 管理者と当該エージェントはその情報にアクセスできる。Windows のホーム、Docker ソケット、SSH エージェントはホスト側に隔離する。ボリュームを削除する前に作業を保存する。

## M3 の生成物を試す

[実験 AP（#43）](https://github.com/nonsugertea7821/CSCL/issues/43) のように x86-64 Linux の ELF を作るとき、生成と実行を分ける。生成物を CSCL 以下に保存し、開発コンテナを起動したまま Windows の別の PowerShell で次の例を実行する。Path は実際のリポジトリ相対パスに置き換える。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Run-Elf.ps1 -Agent codex -Path results/prog.elf
```

- 入力は通常ファイル1個（8 MiB 以下）。PowerShell 5.1 を通るので Base64 で転送する。出力はバイト列の SHA-256 と終了コード（例 `exit 42`）またはシグナル番号。子の標準入出力は捨てる。スクリプト自身の成功は観測の成功を示す。
- 毎回別のコンテナで一般ユーザーとして実行する。通信はループバックに限定し、作業ボリューム、ホストのディレクトリ、認証情報、Docker ソケットから隔離する。ルートファイルシステムを読み取り専用にし、実行用に 16 MiB の tmpfs を使う。Linux capabilities は全て外し、権限昇格を禁止する。
- Docker に CPU 1個、メモリ 256 MiB、プロセス数32を指定する。子には CPU 時間3秒、仮想アドレス空間128 MiB などの制限をかけ、5秒でタイムアウトする。Docker 側の制限は cgroup の有効な環境で確認する。
- この保護が及ぶのはこのコマンドで実行した生成物だけ。既存の AP の run.py は生成直後に自分で実行するため、開発コンテナでそのまま起動すると作業ファイルやログイン情報にアクセスできる。実行箇所を分離して使う。CSCL の domain は語の参照範囲を制御する。
- コンテナは Docker Desktop の Linux カーネルを共有する。意図的に敵対的なコード、カーネルの実験、実デバイスへのアクセスは対象外。必要になる段階でホスト共有を切った使い捨て VM を使う。

## イメージの更新範囲

Codex CLI と Claude Code は両方とも共通イメージに入る。`windows\Update.ps1` は毎回キャッシュを使わずに再ビルドし、両 CLI の latest を取得して版を確認する。`Start.ps1` は切り替え済みのイメージを使い、作業ツリーと認証情報はエージェント別のホームから引き継ぐ。再起動後の自動更新は次節の任意登録で有効にする。`Test-Pr.ps1` の更新対象は試用イメージだけ。

- Docker Official Images の Ubuntu 24.04 LTS と Node.js 24 LTS を使用する。Python 3.12、PyYAML、Git、GitHub CLI、GCC、elan などは Ubuntu 公式の署名付きアーカイブから取得する。個々のパッケージ（特に universe）の保守期間は Ubuntu 本体と異なる。LTS 系列の切り替えは Dockerfile のレビューで行う。
- 公式安定版を使う例外は WSL と Docker Desktop の通常配布版、npm 公式レジストリの `@openai/codex@latest` と `@anthropic-ai/claude-code@latest`。Lean 本体は実験の指定に従って elan で別途取得する。版指定がある証明の再現性を保つため、ホーム内のツールチェーンは実験ごとに管理する。
- 新しいイメージで公開 main を一時 clone して5件の検査を行う。成功時だけ `cscl-dev:current` を更新する。検査用の clone は開発ボリュームから分離する。イメージの更新に失敗した場合は直前の current が残る。空き容量は `docker system df` で確認する。
- イメージ更新で版が変わる。実験の記録には `docker --context desktop-linux image inspect --format '{{.Id}}' cscl-dev:current` の値と実際に使ったツールの版、Git のコミットを残す。

## 任意の端末管理（windows/option）

WSL と Docker Desktop は端末上の他プロジェクトも利用する。端末全体の更新や Desktop の起動・停止を CSCL の操作と連動させたい場合に、以下から目的のコマンドを選ぶ。標準の手順は option ディレクトリを省いても動作する。

- **起動と終了** — `option\Start.ps1` は停止中の Desktop を起動する。自動終了を使う場合は Docker Desktop の Settings → General → Start Docker Desktop when you sign in to your computer をオフにする。最後のシェル終了時、スクリプトが起動した Desktop がアイドルなら停止する。既に起動していた場合や他のコンテナが稼働中の場合は起動状態を保つ。端末を強制終了した場合はタスクトレイで状態を確認する。
- **一括更新** — 他のプロジェクトも含めて作業を保存し、コンテナを閉じる。`docker desktop update --help` で `--quiet` の対応を確認する。`option\Update.ps1` は `wsl --update`、[Docker Desktop の更新](https://docs.docker.com/reference/cli/docker/desktop/update/)、CSCL のイメージ更新の順に実行する。更新のために一時起動した Desktop は検査失敗時も終了処理を行う。ログは `%LOCALAPPDATA%\CSCL\update.log`。
- **ログオン登録** — `option\Register.ps1` は現在のユーザーの `HKCU\Software\Microsoft\Windows\CurrentVersion\Run` に `CSCL-Update` を登録する。再起動後の初回サインイン時に一括更新し、成功した回の起動時刻を記録する。旧版で登録済みの場合は、下記の解除コマンドで旧登録を削除し、継続する場合に新しいパスで再登録する。登録先の dev はエージェントの書き込み先から分離し、レビューした変更だけを反映する。

```powershell
# 必要な操作を個別に実行する。エージェント名には claude も指定できる。
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\option\Start.ps1 codex
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\option\Update.ps1
```

ログオン登録

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\option\Register.ps1
```

登録解除

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\option\Register.ps1 -Remove
```

## PowerShell の操作テスト

通常権限で `powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\tests\WindowsCommands.ps1` を実行する。Docker、WSL、レジストリの操作を模擬して、標準と任意の処理の範囲を確認する。
