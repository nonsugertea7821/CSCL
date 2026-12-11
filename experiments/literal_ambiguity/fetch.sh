#!/bin/sh
# 外部の資料: WordNet（NLTK 配布）を results/tmp/nltk_data に取得する。リポジトリには入れない。
set -e
D="$(dirname "$0")/results/tmp/nltk_data/corpora"
mkdir -p "$D"
curl -sSL -o "$D/wordnet.zip" https://raw.githubusercontent.com/nltk/nltk_data/gh-pages/packages/corpora/wordnet.zip
(cd "$D" && python3 -c "import zipfile;zipfile.ZipFile('wordnet.zip').extractall('.')")
