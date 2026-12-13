#!/bin/bash
set -eu
cd "$HOME"
if [ ! -e CSCL ]; then
    test "${CSCL_EXISTING:-0}" != 1 || { echo "Missing checkout; use restore." >&2; exit 1; }
    git clone -c core.autocrlf=false https://github.com/nonsugertea7821/CSCL.git CSCL
fi
cd CSCL
test "$(git rev-parse --show-object-format)" = sha256
if [ -n "${CSCL_AGENT:-}" ]; then
    hook=$(git rev-parse --git-path hooks/pre-push)
    if [ ! -e "$hook" ] && [ ! -L "$hook" ]; then
        ln -s /usr/local/bin/cscl-pre-push "$hook"
    fi
    if [ -n "${CSCL_REVISION:-}" ]; then
        git checkout --detach "$CSCL_REVISION"
        test "$(git rev-parse HEAD)" = "$CSCL_REVISION"
    fi
fi
exec "$@"
