# Compiles the backend once, for the scripts that read this file. The output stays until a source of it changes. The tool is made
# into machine code too: Lean would otherwise go through it step by step, some twenty times slower. `$load` has Lean use it.
# A file is compiled when all it imports is there, those that do not wait for one another at the same time.
out=${out:-../.cache/lean}
mkdir -p "$out"
export LEAN_PATH="$out"
load="--load-dynlib=$out/libcscl.so"
parts=$(LC_ALL=C ls [A-Z]*.lean [A-Z]*/*.lean)
sum=$(cat $parts build.sh lean-toolchain | cksum)$(echo $parts | cksum)
if [ "$(cat "$out/sum" 2>/dev/null)" != "$sum" ]; then
  # Whoever comes first makes it; the others wait for that.
  (flock 8; [ "$(cat "$out/sum" 2>/dev/null)" != "$sum" ] || exit 0
  rm -rf "$out"/*.olean "$out"/[A-Z]*
  left=$parts; made=""
  while [ -n "$left" ]; do
    wait=""; runs=""
    for f in $left; do
      ready=yes; for i in $(sed -n 's/^import //p' "$f" | grep -vx Lean | tr . /); do [ -e "$out/$i.done" ] || ready=no; done
      [ $ready = yes ] || { wait="$wait $f"; continue; }
      m=${f%.lean}; mkdir -p "$out/$(dirname "$m")"
      lean -R . -o "$out/$m.olean" -c "$out/$m.c" "$f" > "$out/$m.txt" 2>&1 & runs="$runs $!:$m"
    done
    [ -n "$runs" ] || { echo "[FAIL] tool:build / code:goes_in_a_circle / of:[$(echo $wait | sed 's/ /, /g')]"; exit 1; }
    for r in $runs; do
      m=${r#*:}; wait "${r%%:*}" || { cat "$out/$m.txt"; exit 1; }
      touch "$out/$m.done"
      leanc -O1 -DLEAN_EXPORTING -fPIC -c "$out/$m.c" -o "$out/$m.o" & made="$made $!"
    done
    left=$wait
  done
  for p in $made; do wait "$p"; done
  (cd "$out" && leanc -shared -o libcscl.so $(echo "$parts" | sed 's/lean$/o/'))
  echo "$sum" > "$out/sum") 8> "$out/lock" || exit 1
fi
