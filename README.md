# CSCL

[nonsugertea7821/CMT](https://github.com/nonsugertea7821/CMT) の `cscl/` と `cscl.yaml` を取り出し、このリポジトリで育てるための出発点。

- 取得元のコミット: `4c91897e2c1b761f573e5e2b9ce52eead55f5c1f`（履歴は持ち込んでいない）
- `cscl/library/` … CSCL 自身で書いた層（signature, ontology, syntax, runtime, std, ja_basic, en_basic）
- `cscl/bootstrap/` … stage0 の評価器（型検査器・実行検査・表示）
- `cscl/design/`, `cscl/notes.yaml` … 設計の主張とメモ
- `cscl/trial/` … 試作
- `cscl.yaml` … 体系の読み込み設定

## Windows 11 での初回導入と受け入れ試験

[Docker Desktop での導入・試験手順](dev/README.md) に、公開前の実機試験と GitHub Releases からの取得、開発開始、更新と復旧の確認までをまとめた。

## 検査

```bash
pip install pyyaml
python cscl/bootstrap/type_checker/type_checker.py
python cscl/bootstrap/runtime/test_worlds.py
```

`cscl.yaml` は言語の層（`cscl/library/`）だけを範囲にしている。CMT の `exp/` への参照は外した。

## 未整理の点
- `cscl/design/claims.yaml` は CMT の `exp.` の概念（決定・仮説など）を多数使うため、いまは検査の範囲に入れていない。言語の設計の記録をこの体系の中でどう持つかは未決。
- `cscl/trial/` の試作は、CMT の `exp/` に依存するかを未確認。
