#!/bin/bash
cd "/Users/shrey/claude lean compilation/SheffieldHamburger"
L="/Users/shrey/claude lean compilation/lc.sh"
O=.lake/build/lib/lean/SheffieldHamburger
for f in Maps Subexp Bottleneck Generalization; do
  echo "== build $f"
  "$L" SheffieldHamburger/Proofs/$f.lean -o $O/Proofs/$f.olean -i $O/Proofs/$f.ilean 2>&1 | grep -E "error|declaration uses" -A5 | head -12
done
cp SheffieldHamburger/Proofs/Generalization.lean /private/tmp/claude-501/verify/Generalization.lean
echo '#print axioms Sheffield.Proved.generalization' >> /private/tmp/claude-501/verify/Generalization.lean
echo "== axioms Generalization"
"$L" /private/tmp/claude-501/verify/Generalization.lean 2>&1 | grep -E "error|sorryAx|depends on axioms"
echo "== All.lean (single-module import test)"
"$L" SheffieldHamburger/All.lean 2>&1 | grep -E "error|already contains" -A4 | head -30
echo done
