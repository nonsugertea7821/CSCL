#!/usr/bin/env bash
# BFO 2020 の公理化を取る。引数: 保存先ディレクトリ
set -euo pipefail
D="${1:-.cache/bfo}"
rm -rf "$D"
git clone -q https://github.com/BFO-ontology/BFO-2020 "$D"
git -C "$D" checkout -q bd1fb61
