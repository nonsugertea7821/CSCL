#!/bin/bash
set -eu
cd "$HOME"
if [ ! -e CSCL ]; then
    git clone -c core.autocrlf=false https://github.com/nonsugertea7821/CSCL.git CSCL
fi
cd CSCL
test "$(git rev-parse --show-object-format)" = sha256
exec "$@"
