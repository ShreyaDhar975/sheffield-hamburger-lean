# Lean formalization of Sheffield, "Quantum gravity and inventory accumulation" (arXiv 1108.2241v2)

106 theorems stated in Lean 4 and proved (no `sorry`, no custom axioms; only propext, Classical.choice, Quot.sound), including the main theorem (Brownian scaling limit, T1) and the planar-map bijections (for combinatorial maps).

* `NOT_FORMALIZED.md`: final status, what is not covered, corrections to the paper. READ FIRST.
* `SheffieldHamburger/`: the Lean project (Lean 4.36.0, Mathlib v4.36.0).
  * `SheffieldHamburger/Defs.lean`: definitions
  * `SheffieldHamburger/Statements.lean`, `Statements2.lean`: the 106 stated theorems (review these for fidelity to the paper; see the `FAITHFULNESS NOTE` comments)
  * `SheffieldHamburger/Proofs/*.lean`: proofs, namespace `Sheffield.Proved`; main theorem in `Proofs/FinalT1.lean`
  * `SheffieldHamburger/All.lean`: imports everything
* `blueprint.md`, `hard_plans.md`, `survey.md`: planning documents (theorem dependency graph, repaired proof plans, Mathlib survey)
* `source/hamburger.tex`: the paper's LaTeX source. `tools/`: helper scripts. `PROGRESS_LOG.md`: history of the run.

## Build
```
cd SheffieldHamburger
lake exe cache get      # download prebuilt Mathlib (several GB)
lake build              # builds all modules; slow and memory hungry (use nice, one job)
```
To check one file: `lake env lean SheffieldHamburger/Proofs/FinalT1.lean`.
Note: `lake env lean` does not build dependencies; use `lake build` first, or see `tools/assemble.sh`.
Note: `lc.sh` and `tools/*.sh|py` contain absolute paths from the original machine; adjust before reuse.

Workflow followed Scott Armstrong's autoformalization blog post (orchestrator + subagents); proofs were written by Claude (Opus and Sonnet) and independently re-compiled and axiom-checked.
