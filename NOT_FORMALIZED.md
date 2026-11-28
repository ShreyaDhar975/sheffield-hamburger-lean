# Final status: what is and is not formalized

Paper: S. Sheffield, "Quantum gravity and inventory accumulation" (arXiv 1108.2241v2).
Project: `SheffieldHamburger/` (Lean 4.36, Mathlib v4.36.0). Single entry point: `SheffieldHamburger/SheffieldHamburger/All.lean` (imports every file below; compiles with no errors).

## Result
**133 theorems stated in Lean are proved**, with no `sorry` and no custom axioms (the Lean sources contain no `sorry`, `admit`, `axiom` or `native_decide` at all). Each depends only on `propext`, `Classical.choice`, `Quot.sound` (three depend on none).
* Layout: definitions are in `Defs.lean`, `DefsBlocksMaps.lean`, `DefsRemarks.lean` (definitions only). Each of the 133 theorems appears exactly once, in `Proofs/*.lean`, with its docstring, its `FAITHFULNESS NOTE`s and its proof, under the name `Sheffield.X`; helper lemmas are in `Sheffield.Proved.*`. `tools/theorem_names.txt` gives file and line of each. (Until 26 Nov the statements were also kept as `sorry` placeholders in `Statements*.lean` with the proofs as `Sheffield.Proved.X`; those placeholders were deleted and the proofs renamed, with types checked identical: `types_before.txt` = `types_after.txt`.)
* 106 original statements: every numbered theorem, proposition, lemma and the unnumbered claims inside the proofs.
* 27 further claims found by a full scan of the paper, e.g. the triangulation T ∪ T' ∪ Q (U9), the explored region U_k (l.814), the lattice-walk description of the Mullin word (l.810), loop counts, the FK self-dual law, the phase transition at p = 1/2 (q = 4), parameter relations to the DMS conjecture. Definitions in `DefsRemarks.lean`, theorems in `Proofs/Remarks.lean`, `Remarks2.lean`.
* The main theorem is `Sheffield.brownianlimit` (T1) in `Proofs/FinalT1.lean`.
* T1 and R1 are also proved in the paper's own global form (convergence in law in C(R, R^2), respectively C([0,∞), R^2), with the compact-open topology = uniform convergence on compacts): `Proofs/GlobalT1.lean` (`brownianlimitGlobal`), `Proofs/GlobalR1.lean` (`generalizationGlobal`), together with the equivalence with the fixed-interval versions.
* `Proofs/MapsInvariance.lean`: the generalized Mullin/Bernardi bijection is stated and proved literally as a bijection on isomorphism classes of rooted planar maps (`encodeClass_bijective`).
* `Proofs/PaperErrors.lean`: four literal claims are proved false (see below). Two are genuine errors in the paper (L6, U12 table), one is a typo (L12), and one refutes the l.754 sentence only after dropping its qualifier "with the appropriate exponent" (so it is not an error in the paper).

### How it was verified (independently of the agents that wrote the proofs)
* every proof file compiled by me, `#print axioms` on every theorem;
* the types of the 133 theorems were dumped before the restructuring (from the reviewed `sorry` statements) and after it (from the proved theorems): identical (`SheffieldHamburger/types_before.txt`, `SheffieldHamburger/types_after.txt`, written by `tools/verify.lean`, which also checks the axioms). Caveat: the pretty-printed types omit explicit measurable-space arguments (e.g. `wald` prints `MeasurableSet {ω | T ω ≤ n}` for the source's `MeasurableSet[ltFiltration Z hZ n] …`), so read statements in the Lean source;
* the further headline theorems `encodeClass_bijective`, `brownianlimitGlobal`, `generalizationGlobal` (and their `_restrict`/`_iff_restrict` companions) are not among the 133 but are axiom-checked by `tools/verify.lean` too (list: `tools/extra_theorem_names.txt`, types: `SheffieldHamburger/types_extra.txt`);
* the single module `All.lean` compiles;
* three independent fidelity reviews (reviewers saw only the paper and the Lean text): `review_statements1.md` (62 statements: 51 faithful, 11 faithful with documented deviation, 0 suspect), `review_statements2.md` (44: 26 / 18 / 0), `review_statements3.md` (27 + invariance + conjecture definitions: the suspect items were fixed afterwards: a note on `numLoops_eq_components`, reformulated `branchedPolymerTransition`, `quadrangulationsToBrownianMap`, `returnProbabilityPowerLaw`, notes on the interface structures).

## What is NOT proved
1. **Conjectures, open problems, heuristic claims and cited background results** are stated as `Prop` definitions (not theorems) in `Conjectures.lean` (namespace `Sheffield.Conjectures`), each tagged with the paper line. They are not proved: the conjectures are open (e.g. convergence of the loop-decorated maps to CLE-decorated LQG). Objects that do not exist in Lean (LQG, CLE, SLE, the Brownian map, CRT) enter through abstract interfaces; those statements have content only once an interface is instantiated (FAITHFULNESS NOTEs say so; `lqgHasCanonicalMetric` is vacuous by construction and says so).
2. **Claims that could not be stated** at all (too vague, or needing objects not defined here): `claims_not_stated.md` lists each with line number and reason. Notably the loop ↔ cluster structure at l.848 (only the resulting count is stated), Bernardi's construction, Schaeffer's bijection, interpretation/motivation sentences.
3. **The L12a constants:** not machine-checked as false. The length constant needs the correction (counterexample word CcCcCcCccChHC reaches 5M with M = 1, found by a reviewer); the depth correction is a safe weakening, not shown necessary.

## Modelling choices (the statements are faithful up to these)
* Planar maps are **combinatorial maps** (rotation systems; genus 0 via Euler's formula; connected), not topological embeddings in the sphere. The classical equivalence of the two is not formalized. Maps have at least one edge (n ≥ 1); isomorphism classes are taken over the dart set `Fin (2n)` (argued in a docstring, not proved). The Mullin word is defined via first and second visits along the tree tour; its agreement with the paper's lattice walk is stated and proved in `tree_distance_walk`. Rooting/orientation conventions may differ from the paper's figures by a reflection (no bijection or count depends on it).
* T1 is stated for fixed [-T, T] and in the global form; convergence in law = convergence of E[F] for every bounded continuous F; the limit is a realization of four independent `IsBrownianReal` processes.
* R1 reads "arbitrary S_0" as an arbitrary valid embedded stack (A_0 = 0), on [0, T] and on [0, ∞) represented as `ℝ≥0`. Note: R1 at p = 1/2 is proved in Lean, but the paper's own argument (E|E| = ∞ only for p < 1/2) does not cover that case; our proof does.
* φ, Y, J, K are total functions with junk values on a μ-null set. U14 is stated along even n (the event is empty for odd n).

## Corrections to the paper (each marked `FAITHFULNESS NOTE` in the Lean files)
Machine-checked as false in `Proofs/PaperErrors.lean` (standard axioms only). Genuine errors in the paper:
* `not_L6BurgerClaim`: the L6 step "#burgers E_{-1} ≤ #burgers X(-O_1,0)" (counterexample X(-3..0) = H c C c, X = H elsewhere; the simpler X(-1)X(0) = Cc does not work).
* `not_U12TableLiteral`: the paper's component-count rows of the statistics table (one-edge map, T = ∅; the corrected rows are what `encodes_statistics` proves; the literal ones fail in 4292 of 6048 cases at 4 edges, per a reviewer's brute force).

Typo:
* `not_L12Literal`: L12 as printed, with e^{-C_2 n} for all a (false for every p). The paper's proof gives e^{-C_2 a}, which is the bound proved (`wordlength`).

Not an error in the paper:
* `not_GaussianClaim`: "infinitely divisible, mean zero, finite variance ⇒ Gaussian" is false (centred Poisson(1)). But the paper (l.754) says "infinitely divisible *with the appropriate exponent*", i.e. with the √n scaling (a 2-stability condition), and that claim is true. This only shows the qualifier is essential.

Other corrections, not separately machine-checked as falsifications:
* L4: condition on Z_1..Z_n (not Z_k); (1-δ)^{k-1}; β = (b+c)/c; independence, identical distribution and 0 < C are unnecessary.
* l.506: R_0 = 0 (not -1); l.507-508: index j should be m.
* U13 map form: exponent #F = #loops − 1.
* L13 and L16: the paper's sketches had gaps; replaced by rigorous arguments (L16 needs no χ ≠ 2; L13 via a deterministic one-type lemma).
* l.883: the limit of n⁻¹ log μ{X(1,n) = ∅} needs even n. Harmless typos: l.378, l.808, l.810, l.846.
* `Dwalk_eq_disSeg`: the hypothesis `hY` is harmless but unnecessary.

## What a human should still do
* Read the statements of the 133 theorems (`tools/theorem_names.txt` locates them), the definitions in `Defs*.lean`, and the FAITHFULNESS NOTEs: the proofs are machine-checked, the statements were checked by three independent AI reviews and by me, but not by a human mathematician.
* Decide whether the combinatorial-map model of planar maps is acceptable or whether a topological version is wanted (a large separate project).

History of the run: `PROGRESS_LOG.md`. Planning documents: `blueprint.md`, `hard_plans.md`, `survey.md`.
