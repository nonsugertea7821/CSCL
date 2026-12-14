#!/bin/bash
set -eu
cd "$HOME"
if [ ! -e CSCL ]; then
    test "${CSCL_EXISTING:-0}" != 1 || { echo "Missing checkout in existing home." >&2; exit 1; }
    git clone -c core.autocrlf=false https://github.com/nonsugertea7821/CSCL.git CSCL
fi
cd CSCL
test "$(git rev-parse --show-object-format)" = sha256
if [ -n "${CSCL_AGENT:-}" ]; then
    if [ -n "${CSCL_REVISION:-}" ]; then
        git checkout --detach "$CSCL_REVISION"
        test "$(git rev-parse HEAD)" = "$CSCL_REVISION"
    fi
fi
exec "$@"
