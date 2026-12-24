# To be read by the other scripts: Lean on the path, in the version of `lean-toolchain`; it is fetched if it is not there.
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lean > /dev/null 2>&1; then
  dir=$(mktemp -d)
  curl -sSfL https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz | tar xz -C "$dir" &&
    "$dir/elan-init" -y --no-modify-path --default-toolchain "$(cat lean-toolchain)" > /dev/null 2>&1 ||
    { echo "[FAIL] tool:lean / code:not_installed"; exit 1; }
  rm -rf "$dir"
fi
