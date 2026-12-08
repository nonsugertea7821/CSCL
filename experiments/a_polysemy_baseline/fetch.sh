#!/usr/bin/env bash
# 外部資料を取る。引数: 保存先ディレクトリ（nltk_data の形で置く）
set -euo pipefail
D="${1:-.cache/nltk_data}"
mkdir -p "$D/corpora"
for p in wordnet omw-1.4; do
  curl -fsSL -o "$D/corpora/$p.zip" "https://raw.githubusercontent.com/nltk/nltk_data/gh-pages/packages/corpora/$p.zip"
  unzip -q -o "$D/corpora/$p.zip" -d "$D/corpora"
done
