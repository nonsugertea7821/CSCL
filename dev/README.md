# Windows 11 x64 で CSCL を開発する

Docker Desktop の Linux コンテナを使う。Windows には WSL 2、Docker Desktop、起動用の dev ディレクトリを置く。Git、Python、エージェントはコンテナ内で動く。Docker Desktop はこのユーザー専用とし、他の利用者とデーモンを共有しない。

## 初回

1. 仮想化を有効にする。[Microsoft の WSL 手順](https://learn.microsoft.com/windows/wsl/install)に従い、管理者の PowerShell で `wsl --install --no-distribution` を実行し、再起動する。既に WSL 2 を使っている場合は `wsl --update` と `wsl --version` で確認する。
2. [Docker 公式インストーラー](https://docs.docker.com/desktop/setup/install/windows-install/)で per-user、WSL 2、Linux containers を選ぶ。初回起動時に利用条件を確認する。Settings → General で **Start Docker Desktop when you sign in to your computer** をオフにする。TCP 2375 の公開もオフのままにする。通常権限の PowerShell を開き直し、`docker desktop update --help` に `--quiet` があり、`docker --context desktop-linux info` が通ることを確認する。初回設定が終わったらタスクトレイの **Quit Docker Desktop** で終了する。
3. GitHub のレビュー済みコミットの ZIP を取得し、内容を確認して dev フォルダーだけを自分のローカル領域（例 `%LOCALAPPDATA%\CSCL\dev`）に置く。このコピーは Windows がログオン時に実行する。エージェントの書き込み先や共有フォルダーから切り離し、変更はレビュー後に手動で反映する。ダウンロードしたスクリプトがブロックされた場合は内容と配布元を確認して対象ファイルだけプロパティで許可する。
4. その dev フォルダーで通常権限の PowerShell から実行する。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Update.ps1
# 成功後、自動更新を登録する
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Register.ps1
```

## 普段の起動と終了

- Windows 再起動後の初回サインイン時は、更新のために Docker Desktop を一時起動する。更新や検査に失敗した場合も終了処理を行う。イメージの再ビルドと検査中は CPU、ディスク、回線を使う。
- 開発するときだけ Start.ps1 を実行する。更新中なら最大15分待つ。Docker Desktop が停止中なら自動で起動する。
- 作業を終えたらエージェントを終了し、コンテナのシェルで `exit` を実行する。Codex と Claude を併用する場合は最後のシェルの終了時に Docker Desktop を停止する。
- 自動停止の対象は CSCL が起動した Docker Desktop だけ。ほかのコンテナが動作中の場合も起動状態を保つ。起動状態の取得失敗時や端末の強制終了時は、タスクトレイで状態を確認する。必要なら作業を保存して **Quit Docker Desktop** を選ぶ。他の WSL ディストリビューションは停止しない。

## 開発

別々の PowerShell でそれぞれ起動する。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Start.ps1 codex
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Start.ps1 claude
```

初回だけ各ホームの CSCL に clone する。Git の SHA-256 形式を確認し、改行変換をオフにする。作業中の変更は再起動後も残る。作業開始時に各シェルで `git fetch origin` と `git status -sb` で状態を確認する。main から別々のブランチを作る。単独で5件の検査を実行するコマンドは `cscl-check`。

各シェルで本人が認証する。Codex は `codex login --device-auth` の後に `codex`、Claude Code は `claude`。必要に応じて `gh auth login --web` と `gh auth setup-git` を使う。ログイン情報もそれぞれの Docker ボリューム（cscl-codex-home、cscl-claude-home）に残る。Docker 管理者と当該エージェントはその情報にアクセスできる。Windows のホーム、Docker ソケット、SSH エージェントを共有しない。ボリュームを削除する前に作業を保存する。

## M3 の生成物を試す

[実験 AP（#43）](https://github.com/nonsugertea7821/CSCL/issues/43) のように x86-64 Linux の ELF を作るとき、生成と実行を分ける。生成物を CSCL 以下に保存し、開発コンテナを起動したまま Windows の別の PowerShell で次の例を実行する。Path は実際のリポジトリ相対パスに置き換える。

```powershell
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Run-Elf.ps1 -Agent codex -Path results/prog.elf
```

- 入力は通常ファイル1個（8 MiB 以下）。PowerShell 5.1 を通るので Base64 で転送する。出力はバイト列の SHA-256 と終了コード（例 `exit 42`）またはシグナル番号。子の標準入出力は捨てる。スクリプト自身の成功は観測の成功を示す。
- 毎回別の非 root コンテナで実行し、ネットワーク、作業ボリューム、ホストのディレクトリ、認証情報、Docker ソケットを渡さない。ルートファイルシステムを読み取り専用にし、実行用に 16 MiB の tmpfs を使う。Linux capabilities は全て外し、権限昇格を禁止する。
- Docker に CPU 1個、メモリ 256 MiB、プロセス数32を指定する。子には CPU 時間3秒、仮想アドレス空間128 MiB などの制限をかけ、5秒でタイムアウトする。Docker 側の制限は cgroup の有効な環境で確認する。
- この保護が及ぶのはこのコマンドで実行した生成物だけ。既存の AP の run.py は生成直後に自分で実行するため、開発コンテナでそのまま起動すると作業ファイルやログイン情報にアクセスできる。実行箇所を分離して使う。CSCL の domain は語の参照範囲を制御する。
- コンテナは Docker Desktop の Linux カーネルを共有する。意図的に敵対的なコード、カーネルの実験、実デバイスへのアクセスは対象外。必要になる段階でホスト共有を切った使い捨て VM を使う。

## 更新の範囲と復旧

- 登録先は現在のユーザーの `HKCU\Software\Microsoft\Windows\CurrentVersion\Run` の `CSCL-Update`。再起動後の初回サインイン時に実行する。ログオン前は動かない。起動時刻で成功を記録し、同じ起動中の再ログインでは成功済みの更新を省く。
- Microsoft の `wsl --update`、[Docker Desktop の更新](https://docs.docker.com/reference/cli/docker/desktop/update/)（`docker desktop update --quiet`）、Docker の `build --pull --no-cache` の順で実行する。既存の開発コンテナを閉じてから手動更新する。Windows 側で再起動や権限確認を求められた場合は対応後に再実行する。
- Docker Official Images の Ubuntu 24.04 LTS と Node.js 24 LTS を使用する。Python 3.12、PyYAML、Git、GitHub CLI、GCC、elan などは Ubuntu 公式の署名付きアーカイブから取得する。個々のパッケージ（特に universe）の保守期間は Ubuntu 本体と異なる。LTS 系列の切り替えは Dockerfile のレビューで行う。
- LTS 系列を指定しない例外は WSL と Docker Desktop の通常配布版、npm 公式レジストリの `@openai/codex@latest` と `@anthropic-ai/claude-code@latest`。プレビュー版は指定しない。Lean 本体は実験の指定に従って elan で別途取得する。版指定がある証明の再現性を保つため、ホーム内のツールチェーンはイメージ更新の対象外。
- 新しいイメージで公開 main を一時 clone して5件の検査を行う。成功時だけ `cscl-dev:current` を更新する。開発ボリュームはこの検査に使わない。イメージの更新に失敗した場合は直前の current が残る。WSL と Docker Desktop の更新は独立して適用される。
- ログは `%LOCALAPPDATA%\CSCL\update.log`。失敗時は初回と同じ Update.ps1 で再試行できる。登録解除は `powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File .\windows\Register.ps1 -Remove`。キャッシュや旧イメージは自動削除しない。空き容量を `docker system df` で確認する。
- イメージ更新で版が変わる。実験の記録には `docker --context desktop-linux image inspect --format '{{.Id}}' cscl-dev:current` の値と実際に使ったツールの版、Git のコミットを残す。
