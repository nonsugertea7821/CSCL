# Windows 11 x64 で CSCL を開発する

通常の手順では、開発者が起動した Docker Desktop の Linux コンテナ環境（`desktop-linux`）を使う。CSCL が操作するのは専用のイメージ、コンテナ、ボリュームとローカルの作業状態。WSL と Docker Desktop の管理は開発者が行う。

| 操作 | 標準のコマンド | 端末管理も行う場合（任意） |
|---|---|---|
| 初回構築・更新 | `windows\Update.ps1` | `windows\option\Update.ps1` |
| 開発シェルを開く | `windows\Start.ps1 codex` | `windows\option\Start.ps1 codex` |
| シェルで `exit` | 対象の開発コンテナを終了 | 最後のシェル終了時に条件を満たせば Desktop も終了 |
| サインイン時の更新 | 開発者が更新時期を管理 | `windows\option\Register.ps1` で登録 |

## 初回と更新

1. [Microsoft の WSL 手順](https://learn.microsoft.com/windows/wsl/install)と [Docker 公式の導入手順](https://docs.docker.com/desktop/setup/install/windows-install/)を参照し、WSL 2 と Docker Desktop を用意する。既存環境では Docker Desktop を起動し、`docker --context desktop-linux info` で Linux エンジンへの接続を確認する。
2. レビュー済みコミットから dev ディレクトリを取得し、自分のローカル領域（例 `%LOCALAPPDATA%\CSCL\dev`）に置く。ダウンロードしたスクリプトがブロックされた場合は内容と配布元を確認して対象ファイルだけプロパティで許可する。
3. CSCL のシェルを閉じ、dev ディレクトリで通常権限の PowerShell から次を実行する。初回と手動更新に同じコマンドを使う。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Update.ps1
```

## 開発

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
