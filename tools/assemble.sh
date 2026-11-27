#!/bin/bash
# Rebuild all SheffieldHamburger modules in dependency order (one at a time, via lc.sh),
# then run tools/verify.lean (types and axioms of the 133 theorems).
# Usage: tools/assemble.sh [FirstModuleToRebuild]   e.g.  tools/assemble.sh Proofs/Maps
cd "/Users/shrey/claude lean compilation/SheffieldHamburger" || exit 1
L="/Users/shrey/claude lean compilation/lc.sh"
O=.lake/build/lib/lean/SheffieldHamburger
MODS="Defs DefsBlocksMaps DefsRemarks Proofs/Reduction Proofs/Martingales Proofs/Stacks
Proofs/FosterLyapunov Proofs/Words Proofs/Variance Proofs/VarianceChain Proofs/AllMatched
Proofs/Tails Proofs/InfStacks Proofs/Blocks Proofs/Easy2 Proofs/Maps Proofs/L14 Proofs/Tightness
Proofs/Subexp Proofs/Brownian Proofs/BrownianS7 Proofs/BrownianWalk Proofs/Fractions
Proofs/Fractions2 Proofs/FinalT1 Proofs/Generalization Proofs/Bottleneck Conjectures
Proofs/MapsInvariance Proofs/Remarks Proofs/Remarks2 Proofs/PaperErrors Proofs/GlobalT1
Proofs/GlobalR1 All"
started=0; [ -z "$1" ] && started=1
for m in $MODS; do
  [ "$m" == "$1" ] && started=1
  [ $started == 0 ] && continue
  echo "== $m"
  mkdir -p "$(dirname $O/$m.olean)"
  if ! "$L" SheffieldHamburger/$m.lean -o $O/$m.olean -i $O/$m.ilean 2>&1 | grep -E "error|declaration uses" -A5 | head -20; then :; fi
done
echo "== verify"
"$L" ../tools/verify.lean
