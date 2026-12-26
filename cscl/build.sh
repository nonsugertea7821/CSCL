# Compiles the state side once, for the scripts that read this file. The output stays until a source of it changes. The tool is made
# into machine code too: Lean would otherwise go through it step by step, some twenty times slower. `$load` has Lean use it.
out=${out:-../.cache/lean}
mkdir -p "$out"
export LEAN_PATH="$out"
load="--load-dynlib=$out/libcscl.so"
modules="Word Category Notation Lexicon Instance Static File Shape"
sum=$(cat Word.lean Category.lean Notation.lean Lexicon.lean Instance.lean Static.lean File.lean Shape.lean build.sh lean-toolchain | cksum)
if [ "$(cat "$out/sum" 2>/dev/null)" != "$sum" ]; then
  # Whoever comes first makes it; the others wait for that.
  (flock 8; [ "$(cat "$out/sum" 2>/dev/null)" != "$sum" ] || exit 0
  for m in $modules; do lean -o "$out/$m.olean" -c "$out/$m.c" $m.lean > "$out/$m.txt" 2>&1 || { cat "$out/$m.txt"; exit 1; }; done
  made=""
  for m in $modules; do leanc -O1 -DLEAN_EXPORTING -fPIC -c "$out/$m.c" -o "$out/$m.o" & made="$made $!"; done
  for p in $made; do wait "$p"; done
  (cd "$out" && leanc -shared -o libcscl.so Word.o Category.o Notation.o Lexicon.o Instance.o Static.o File.o Shape.o)
  echo "$sum" > "$out/sum") 8> "$out/lock" || exit 1
fi
