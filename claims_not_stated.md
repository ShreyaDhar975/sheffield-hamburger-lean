# Paper claims that are not stated in Lean

Paper: S. Sheffield, "Quantum gravity and inventory accumulation" (`source/hamburger.tex`; line numbers refer to it).

Where the paper's claims are covered:
* the 106 original statements (all proved; `tools/theorem_names.txt` locates each in `Proofs/*.lean`).
* `Proofs/Remarks.lean`, `Proofs/Remarks2.lean` (definitions in `DefsRemarks.lean`): the remaining theorem-like claims, including (a) U9 "T ∪ T' ∪ Q is a triangulation" (`triangulation_spec`, `tour_triangles`), (b) l.814 explored region (`explored_simply_connected`, `explored_boundary_eq_stack`, `explored_add_order`), the lattice walk of l.810 (`tree_distance_walk`), and smaller claims.
* `Conjectures.lean`: conjectures, open problems, heuristic claims and cited background results, as `Prop`-valued definitions (not theorems), with abstract interfaces for LQG, CLE, SLE, the Brownian map, CRTs.

This file lists only what is in **none** of these files, with the reason.

## 1. Too vague to state precisely

| Line | Claim | Why not stated |
|---|---|---|
| 148 | Quadrangulations "can be interpreted as Riemannian surfaces, obtained by gluing together unit squares". | An interpretation, not an assertion. The combinatorial content (`Q(M)` is a planar quadrangulation) is U8. |
| 148, 159 | "We are interested in the scaling limits of these random loop-decorated surfaces." | Motivation. |
| 329 | Relation of the `p = 1` dynamics to the Brownian snake; "the head of the snake drags the body along". | Informal analogy, no precise assertion. |
| 329 | "When `p ∈ (0,1)` the transition probabilities are averages of the extreme cases `p = 0` and `p = 1`." | True by definition of `μ` (the law of each symbol is the `p`-mixture); nothing to state beyond `symLaw`. |
| 562 | "In a sense, it will imply that the infinite random surface models ... have infinitely many small bottlenecks." | The precise version is `Conjectures.bottlenecksPositiveFraction`; "in a sense" itself is not further formalizable. |
| 893-894 | "`Y(·)` can be used to construct an infinite random surface with an infinite spanning tree and spanning dual tree"; "Theorem T1 can be understood as a scaling limit result about this random pair of infinite trees". | A construction and an interpretation. Infinite (non-compact) planar maps are not modelled; the finite-volume bijection is U10/U11 and the local limit is U15. |
| 916 | Exploration path / driving-function interpretation of the paper's approach. | Interpretation. |
| 925 | "We expect statements of this kind to be true, but proving them will require new ideas" (coupled surfaces close as metric spaces or conformally). | The paper does not say which statements; no precise conjecture is given. |
| 927 | The question whether two maps with close driving functions can be conformally mapped to each other with close exploration paths. | Neither "close" nor the conformal structure of a discrete surface is specified; there is no precise statement to formalize. |
| 166, 923 | Lists of later works (convergence in stronger topologies, tail exponents, multi-burger generalization, sandpile result). | Citations without stated results. |

## 2. Statements about objects defined elsewhere that we do not define

| Line | Claim | Why not stated |
|---|---|---|
| 161 (and footnote), 846 | The bijection "is equivalent to a construction by Bernardi when the planar map is fixed (Section 4 of MR2438581)"; Bernardi's many-to-one map and his suggestion to combine it with Mullin's bijection. | Requires formalizing Bernardi's construction (a different algorithm on maps with an edge subset). Out of scope; our U11 is defined by the decoding relation instead. |
| 881 | The self-dual FK model "is in turn related to the critical `q`-state Potts model". | "Critical" refers to the critical point of an infinite-volume model (not defined for finite maps). The finite identity (FK representation of the Potts partition function) is `Conjectures.fkPottsIdentity`, and the self-dual FK law of `T` given `M` is the theorem `fk_selfdual_law`. |
| 912 | "Prior to these recent works, it was known that these random metric spaces converge along subsequences, and any subsequential limit is a.s. homeomorphic to the sphere." | Needs random compact metric spaces up to isometry with a homeomorphism type; the GH convergence to the Brownian map (the stronger result) is stated abstractly as `Conjectures.quadrangulationsToBrownianMap`. |
| 912 | "So far there has been little success in extending the metric space theory to more general FK-weighted surfaces." | A remark on the literature. |
| 916 | The Schaeffer bijection uses a breadth-first tree whose diameter scales like a different power. | Concerns a different bijection (Schaeffer), not defined here. |
| 918 | CLE determines a continuum space-filling exploration path; branch lengths of the trees are well defined on LQG [cited]. | Statements about CLE/LQG objects whose definitions are not available; the consequence used by the paper (the driving function law) is `Conjectures.matingOfTrees`. |
| 927 | Gill-Rohde results on Brownian motion on the random surfaces and parabolicity. | Cited results about random walks on infinite maps (not modelled). |
| 848 | The loop ↔ cluster structure: each loop `L ≠ L_0` is the outer boundary of exactly one cluster (cluster inside) or one dual cluster (dual cluster inside), giving two types of loops, and every cluster and dual cluster has a unique outer-boundary loop. | Only the resulting count `#loops = #comp(T) + #comp(T') − 1` is stated and proved (`numLoops_eq_components`, with a FAITHFULNESS NOTE), together with the table counts (`encodes_statistics`). The structural statement needs "inside/outside of a loop on the sphere"; a faithful combinatorial encoding (which component of `T` or `T'` a loop bounds, and on which side) was not formalized. |

## 2b. Claims covered elsewhere (pointers)

| Line | Claim | Where it is covered |
|---|---|---|
| 329 | Precise `p = 1` dynamics: every decrease of `𝒞_n` backtracks along `X(-∞,n)` (each order removes the top burger), every increase changes `𝒟_n` by a coin toss, and the stack `X(-∞,n)` is i.i.d. fair. | The stack law is `p_one_stack_iid` (proved). "Each order removes the top burger" holds by definition, since at `p = 1` all orders are `F` a.s. (`rmk2_FO_ae` in `Proofs/Remarks2.lean`) and `F` fills the top burger (`Reduced.fill .flex`). That burger types are i.i.d. and independent of the count walk is the product structure of `μ` (`cnt_law`, `measurePreserving_swapSeq`). The coin-toss statement for `𝒟_n` is not stated as a separate theorem. |
| 843 | The second triangle of a fictional quadrilateral corresponds to consumption of the top burger. | Built into the encoding relation `Encodes`/`EncodesVia` (`mullinWord Tt = resolveWord w` with `w̄ = ∅`, so each `F` consumes the top burger, which has the type of the resolved order). Existence and uniqueness are `encodes_existsUnique` and `encodes_surjective`. |
| 906 | `X(-∞,n)` corresponds to a branch of the tree and `X(n,∞)` to a branch of the dual tree. | Finite-volume version: `explored_boundary_eq_stack` (stack burgers = boundary vertices of `U_k`) and `tree_distance_walk` (stack heights = tree and dual-tree distances to the root). The infinite-volume trees are not modelled. |
| 808, 810 | Orientation and rooting conventions ("`V` on the left, `F` on the right", `e_0` "next clockwise" from the root edge). | Not stated; our conventions may differ from the paper's by a reflection. This is documented in the FAITHFULNESS NOTE of `CombMap.mullinWord` and in `tour_triangles`. None of the bijection or counting statements depend on it. |

## 3. Proof-internal steps of results that are stated and proved

The following are intermediate assertions inside proofs. Each is subsumed by a stated (and proved) result, so they are not stated separately: optional stopping steps of §3.1 (l.382-406, covered by V2-V6); the i.i.d. blocks `X(-J_{k+1}, -J_k-1)` (l.493, covered inside the proof of L5); the Markov-chain/renewal facts in the proofs of L6 and P4 (l.526-585, l.574-578); "every possible positive gap length has positive probability" (l.574); the measures `μ_n`, `μ_∞` and the Radon-Nikodym comparison in the proof of L16 (l.717-736; L16 is proved by a different argument); "with probability at least .25, `j̃ ∈ {0,…,n/2}`" (l.732); "the conditional probability cannot be smaller than exponentially small in `m`" (l.886, covered by U14); the Cramér-based concentration of block empirical measures under the conditioning `X(1,N) = ∅` (l.888-890, proof-internal for U15, covered by `infinite_volume_limit`; Cramér's theorem itself is `Conjectures.cramerFinite`). The shape claim of l.580 is stated (`bottleneck_word_shape`).

## 4. Claims stated in the paper that are false or ill-posed as written

Besides those recorded in `NOT_FORMALIZED.md` (the l.687 exponent, the swapped U12 rows, the l.754 Gaussian claim, the L4 typos, l.506, l.507):
* **l.883** (e.logprobtozero): `n⁻¹ log μ{X(1,n) = ∅}` is `log 0 = −∞` for odd `n` (a word reducing to `∅` has even length), so the limit only makes sense along even `n`; `logprobtozero` is stated for `n = 2m` (FAITHFULNESS NOTE there).
* **Harmless typos:** l.378 "`X(0) = 0`" should read "`X(0) = F`" (see `phi_zero_of_flex`); l.808 "next clockwise … from `e_0`" should read "from `e`"; l.810 "`e_2` is the number of edges in `T'`" should read "`d_2`"; l.846 "`W̄ = 0`" should read "`W̄ = ∅`".

All statements of `Proofs/Remarks*.lean` were brute-force checked (planar maps with at most 4 edges; words of length at most 10) before being stated, and none was found to be false.
