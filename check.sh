#!/usr/bin/env bash
# Run from the folder lean/ after `lake build`: no sorry, no own axioms, only the three standard axioms, all audit files pass.
set -euo pipefail
if grep -rnE '\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*axiom\b' --include='*.lean' SignalBoundary SignalBoundary.lean Audit \
   | grep -vE '^Audit/Meta\.lean:'; then   # Meta.lean names these words in order to look for them
  echo "FORBIDDEN construct in the sources"; exit 1; fi
extra() { tr '\n' ' ' < "$1" | grep -oE 'depends on axioms: \[[^]]*\]' | sed -E 's/propext|Classical\.choice|Quot\.sound|depends on axioms:|[][, ]//g' | grep . ; }
lake env lean SignalBoundary.lean > axioms.txt
total=$(grep -c '^#print axioms' SignalBoundary.lean)
good=$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' axioms.txt || true)
echo "theorems with exactly the standard axioms: $good of $total"
[ "$good" -eq "$total" ] || { cat axioms.txt; exit 1; }
for f in Audit/*.lean; do echo "== $f"; lake env lean "$f" > audit.txt || { cat audit.txt; exit 1; }   # Meta.lean fails by itself on anything unexpected
  if grep -n 'sorry' audit.txt || extra audit.txt; then echo "SUSPICIOUS output"; exit 1; fi; done
rm -f axioms.txt audit.txt; echo "all checks passed"
