# Tells what came out of holding what was seen against sources, in the words both were said in. `seen`: the sentences of what was seen;
# `as`: what it is called when it holds; `of`: for each source what its sentences are called, and the file that says them.
function text(w) { return "\"" (w in said ? said[w] : w) "\"" }
BEGIN {
  while ((getline l < seen) > 0) told[++n] = l
  m = split(of, o, " ")
  for (f = 1; f < m; f += 2) { k = 0; while ((getline l < o[f + 1]) > 0) if (l !~ /^An? [^ ]+ [^ ]+ is an? /) said[o[f] "_" ++k] = l }
}
{ sub(/^.*\.lean:[0-9:]* /, "") }
/fits:/ {
  i++; ok = /^\[OK\]/; sub(/.*code:/, "code:"); line = ""
  while (match($0, /[a-z]+_[0-9]+/)) { line = line substr($0, 1, RSTART - 1) text(substr($0, RSTART, RLENGTH)); $0 = substr($0, RSTART + RLENGTH) }
  print (ok ? "[OK]" : "[FAIL]") " " as ":\"" told[i] "\"" (ok ? "" : " / " line $0); next
}
match($0, /interpretation:[a-z]+_[0-9]+/) { w = substr($0, RSTART + 15, RLENGTH - 15); sub(/interpretation:[a-z_0-9]+/, "interpretation:" text(w)); if (/\[\]/) sub(/\[INFO\]/, "[OPEN]") }
/INFO|FAIL|interpretation:/ { print }
