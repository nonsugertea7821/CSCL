#!/bin/sh
# 外部の資料: CMT（CSCL の取り出し元）の履歴。リポジトリには入れない。
# 使い方: CMT_DIR=/path/to/cmt sh fetch.sh   （既定は ./cmt_clone。履歴全体が要るので --depth は付けない）
set -e
CMT_DIR="${CMT_DIR:-./cmt_clone}"
if [ -d "$CMT_DIR/.git" ]; then
  git -C "$CMT_DIR" fetch origin
else
  git clone https://github.com/nonsugertea7821/CMT "$CMT_DIR"
fi
git -C "$CMT_DIR" rev-parse HEAD
