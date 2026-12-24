# Compiles the state side once, for the scripts that read this file. The output stays until a source of it changes.
out=../.cache/lean
mkdir -p "$out"
export LEAN_PATH="$out"
sum=$(cat Word.lean Category.lean Notation.lean Lexicon.lean Instance.lean Static.lean File.lean Shape.lean lean-toolchain | cksum)
if [ "$(cat "$out/sum" 2>/dev/null)" != "$sum" ]; then
  for m in Word Category Notation Lexicon Instance Static File Shape; do lean -o "$out/$m.olean" $m.lean; done
  echo "$sum" > "$out/sum"
fi
