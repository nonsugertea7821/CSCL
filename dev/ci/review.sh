#!/bin/bash
# The previous release is data only. Recheck its locks and exported filesystem.
set -euo pipefail
work=$(mktemp -d)
gh release download cscl-dev -D "$work" -p audit.json -p Cargo.lock -p package-lock.json -p image.tar
(
    cd "$work"
    gh attestation verify audit.json --repo "$GH_REPO" --signer-workflow "$GH_REPO/.github/workflows/tools.yml" --source-ref refs/heads/main
    jq -r '"\(.lock)  Cargo.lock\n\(.npm)  package-lock.json\n\(.archive)  image.tar"' audit.json | sha256sum --check
    jq '.packages[""]' package-lock.json > package.json
)
cargo run --locked --example ci -- report "$work"
