# Independent review: `Statements3.lean`, `Conjectures.lean`, `Proofs/MapsInvariance.lean`, `claims_not_stated.md`

Paper: Sheffield, "Quantum gravity and inventory accumulation" (`source/hamburger.tex`).
I did not compile anything. I read the statements against the paper text and the definitions in
`Defs.lean`, `Statements.lean` and `Statements2.lean`. I checked the combinatorial constructions by
hand (unfolding `triSigma`, the face permutation and `tour` on darts), the formulas by hand, and the
two figure words and worked examples with a small script that re-implements `reduce`.

Verdict scale: FAITHFUL / FWDD (faithful with a documented deviation, and the note is correct) /
SUSPECT / WRONG.

## 1. Table: `Statements3.lean` (27 theorems)

| # | Name | Paper | Verdict | One-line reason |
|---|---|---|---|---|
| 1 | `triangulation_spec` | l.808 | FWDD | `tri` is the right rotation system: restricted to Q-darts it is exactly `quad.σ`, the diagonal of edge `d` is inserted in the corner of the quadrilateral of `d`, faces are triangles, `V+F` vertices, `3n` edges, `2n` faces, exactly one diagonal per triangle. The note (arbitrary edge subset, combinatorial embedding) is correct. |
| 2 | `tour_triangles` | l.808, l.826 | FWDD | Checked by hand: the face of `inl(inr(σ⁻¹d))` is `{inl inr σ⁻¹d, inr d, inl inl αd}` for `d ∈ T` and `{inl inr σ⁻¹d, inl inl d, inr d}` for `d ∉ T`. Both contain the next Q-dart and the diagonal of `d`. Steps and triangles are in bijection. |
| 3 | `explored_simply_connected` | l.814 | FWDD | A combinatorial proxy, and an adequate one: parts 1 and 2 give edge-connectivity of `U_k` and of its complement, which with Alexander duality gives `H₁ = 0`, and hence `π₁ = 0` for a planar 2-complex. The `χ = 1` clause is in fact implied by the other parts. The note honestly says the topological step is not formalized. |
| 4 | `explored_boundary_eq_stack` | l.814 | FWDD | Boundary of `U_k` = {root, dual root} ∪ vertices of the stacked burgers, for `1 ≤ k < N`. This is slightly stronger than the paper, since it also asserts that the root and dual root lie on the boundary. The "outer" note is fine. Injectivity is stated; the bijection "non-root vertices of `T` ↔ hamburgers" only follows by counting (see §2). |
| 5 | `explored_add_order` | l.814 | FAITHFUL | "First in `U_{i+1}`, not in `U_i`" and "first interior at `U_{j+1}`", with monotone `U_k`. The indexing matches the paper (a symbol at step `i` is the triangle `i`). |
| 6 | `tree_distance_walk` | l.810 | FWDD | The tree distance in `T` (resp. `T'` on `M.dual`) is the partial sum of `hVal` (resp. `cVal`). The V- and F-endpoints of `e_i` are correctly identified as the vertex and the face (σα-cycle) of `d_i`. The note is correct. |
| 7 | `tour_bijective` | l.826 | FAITHFUL | Each Q-edge is crossed exactly once, by exactly one loop. |
| 8 | `flip_numLoops` | l.834 | FWDD | A true permutation fact (`tour_{TΔ{e,αe}} = tour_T ∘ (e αe)`). The paper's specific claim follows because the two triangles of the flipped quadrilateral lie on `L₀` and in `C_j`. The canonical "last triangle" choice is not formalized, and the note says so. |
| 9 | `numLoops_eq_one_iff` | l.834 | FAITHFUL | One loop iff spanning tree. |
| 10 | `numLoops_eq_components` | l.848 | SUSPECT (minor) | The formula `#loops = k(T)+k(T')-1` is correct, but it is only the counting shadow of l.848. The loop ↔ cluster/dual-cluster correspondence and the two loop types are not stated, and there is no FAITHFULNESS NOTE. |
| 11 | `numLoops_add_numVertices` | implicit at l.881 | FAITHFUL | Correct (it follows from #10 and Euler's formula for `(V,T)`). It is the identity behind "given M, T is self-dual FK"; the paper never writes it out. |
| 12 | `fk_selfdual_law` | l.881 | FWDD | Weight `q^{k(T)} √q^{|T|}` with `√q = 2p/(1-p)` is the self-dual FK weight. `p > 0` is needed and is assumed. Fixing a labelled `(M,r)` is harmless because rooted maps have no non-trivial automorphisms. |
| 13 | `example_forward` | l.200-212 | FAITHFUL | All 9 reduced words match the table (re-computed). |
| 14 | `example_backward` | l.223-235 | FAITHFUL | All 9 match, including the `F` rows (re-computed). |
| 15 | `example_matches` | l.277 | FAITHFUL | `φ(3)=1`, `φ(5)=2`, 0-indexed. |
| 16 | `figure_words` | l.810, l.845 | FAITHFUL | Both words were transcribed letter by letter correctly (checked). Both reduce to `∅`, the second has 5 `F`. It does not, and cannot, check that they encode the pictured maps; the docstring does not claim this. |
| 17 | `phi_zero_of_flex` | l.378 | FAITHFUL | Deterministic on `{X 0 = F, J < ∞}`: `X(-J)` is a burger, the only one in `X(-J,-1)`, and `F` eats it. `phi`'s `choose` is unique by `isMatch_unique_left`. |
| 18 | `cnt_law` | l.282, 347, 468 | FAITHFUL | Increments are i.i.d. fair signs, and the law of `Ktime` does not depend on `p`. |
| 19 | `p_zero_walk` | l.329, 347 | FAITHFUL | `(disc, cnt)` steps are i.i.d. uniform on `{±1}²`: C=(-1,+1), H=(+1,+1), c=(+1,-1), h=(-1,-1). |
| 20 | `p_one_stack_iid` | l.329, 347 | FAITHFUL | `pastStackSeq` read from the top is i.i.d. fair. |
| 21 | `variance_C_D` | l.620 | FAITHFUL | `Var 𝒞_N = N` exactly, `Var 𝒟_N ≤ 4N`, for a fixed valid `S₀`. |
| 22 | `flex_count_small` | l.752, 758 | FWDD | The expectation form is stronger than the paper but true (domination by `|X(1,n)|/√n`, which is uniformly integrable). It is correctly noted. |
| 23 | `phase_transition` | abstract, l.159, 350 | FAITHFUL | See remark R1: the `p < 1/2` side is expressed only through the variance, which is the paper's own (Lemma 3.1) formulation. |
| 24 | `contours_identical` | l.906 | FWDD (weak) | Parts 1-2 are pointwise identities, and part 3 is `maxAbsD` restated, so the content is exactly the `p ≥ 1/2` half of #23. The CRT identification is honestly deferred. It is one-sided in time and does not state that each contour converges to `B²/2`. |
| 25 | `bottleneck_word_shape` | l.580 | FAITHFUL | True as stated, `F` in `v` included (an `F` is never unfilled, by counting). Raw words are fine because an all-burger reduced word is a burger list. |
| 26 | `phase_transition_q` | abstract l.133 | FAITHFUL | Elementary and correct. |
| 27 | `dms_parameters` | l.921 fn. | FWDD | Verified: `8π/κ ∈ [π,2π)` gives `q ∈ [0,4)`; `γ ∈ [√2,2)`; `κ=8 ⇔ q=0 ⇔ p=0`; `q = 4cos²(4π/κ)` with `cos(4π/κ) ≤ 0`, so `p/(1-p) = √q/2 = -cos(4π/κ)`. `Corr(L,R) = (1-α)/(1+α) = p/(1-p)` for `α = 1-2p`. This matches the DMS correlation `-cos(4π/κ')`. The note is correct. |

Totals for `Statements3.lean`: **FAITHFUL 16, FWDD 10, SUSPECT 1, WRONG 0.**

## 1b. Table: `Proofs/MapsInvariance.lean`

| Name | Paper | Verdict | Reason |
|---|---|---|---|
| `mullinWord_of_riso` | U10 well-definedness | FAITHFUL | Isomorphic tree-rooted maps have the same word. It holds even without a spanning-tree hypothesis, which only makes it stronger. |
| `encodes_of_riso` | U11 well-definedness | FAITHFUL | `Encodes` transports along `RIso` (with `Tt ↦ Tt.map e`). |
| `RootedMapData` | l.846 | FAITHFUL | `CombMap (Fin (2n))` with `IsPlanar` (so `α` is a fixed-point-free involution, giving exactly `n` edges), root dart and α-closed `T`. Every rooted planar map with `n` edges and an edge subset has such a labelled representative. |
| `MapClass` | l.846 | FAITHFUL | Quotient by `RIso`: a dart bijection conjugating `σ` and `α`, sending root to root and `T` to `T'`. This is orientation-preserving isomorphism of rooted maps, the standard notion. It does not allow orientation reversal, and it should not. |
| `encodeClass_bijective` | l.846 | FAITHFUL | A bijection `MapClass n → {w : |w| = 2n, w̄ = ∅}` for `n ≥ 1`. `Encodes` is the graph of the paper's decoding map (resolve `F`, apply Mullin, flip the `F`-edges), so the bijection is the paper's, up to the reflection convention noted at `mullinWord`. `n ≥ 1` is necessary (`RootedMapData 0` is empty while `ReducedWords 0 = {[]}`) and is documented in U10/U11. The canonical `T̃`-construction (l.828-834) is not formalized as an algorithm; this is documented in `NOT_FORMALIZED.md`. |

## 1c. Table: `Conjectures.lean`

| Name | Paper | Tag | Verdict | Reason |
|---|---|---|---|---|
| `fkWordLaw` (infra) | l.878 | – | FAITHFUL | Conditioned law of `X(1..2n)`. The map is measurable (it depends on finitely many coordinates, and the target has `⊤`). |
| `scalingLimitExists` | abstract, l.903 | CONJECTURE | FWDD | The topology/embedding `E` is a parameter, so the Prop is trivially satisfiable (`S = Unit`). This is flagged. |
| `lqgCLELimit` | abstract, l.908, 881 | CONJECTURE | FWDD | Parameters correct (`q=2+2cos(8π/κ)`, `γ=√(16/κ)`, `p=√q/(2+√q)`, `q∈(0,4)`, `κ∈(4,8)`). The `IsLQGCLE` predicate is abstract, which is flagged. |
| `fkLoopsConvergeToCLE` | l.881 | CONJECTURE | FWDD | Stated for FK planar maps, whereas the cited conjectures are mainly for lattices; the note says this. Abstract `LoopSpace`, but its structure has no FAITHFULNESS NOTE. |
| `branchedPolymerTransition` | l.904 | CONJECTURE (physics) | **SUSPECT** | `metricOf : ℕ → List Sym → GHSpace` does not depend on `p`, yet the right distance normalization does: `n^{-1/2}` in the CRT phase and `n^{-1/d_γ}` (with `γ` depending on `p`) in the LQG phase. With the real objects, no single `metricOf` can satisfy both halves, so the Prop as typed is false under any faithful instantiation. See S2. |
| `BottleneckDensityPositive` / `bottlenecksPositiveFraction` | l.562, 906 | CLAIM (heuristic) | FWDD | The density of `bottleneckSet` (sizes `K` with `X(m₋,m₊)=∅`) along the branch `X(-∞,0)` is a reasonable reading. Note: the paper presents this as *implied* by P4's renewal argument, so it is closer to an unproved corollary than to a physics heuristic. It could have been a theorem target. |
| `bottlenecksAtCritical` | l.906 | OPEN PROBLEM | FAITHFUL | The same Prop at `p = 1/2`. |
| `pOneDiscrepancyQuarter` | l.347-348 | CLAIM (heuristic) | FWDD | `E|𝒟_n| ≍ n^{1/4}` for `n ≥ 1`. This is true (conditional variance ≍ √n), and not trivially false because `E|𝒟_n| > 0` for all `n ≥ 1`. It is elementary enough to have been a theorem. |
| `cramerFinite` | l.888 | BACKGROUND | FAITHFUL | An open `A ∋ a` is equivalent to a neighbourhood (monotone in `A`). Correct and true (the `n = 0` case is absorbed by `C`). |
| `optionalStoppingBoundedBelow` | l.357 | BACKGROUND | FWDD | Correct (Fatou). The ℕ-valued `K` and the `b + ∫⁻` form are noted. |
| `shiftInvariantZeroOne` | l.285 | BACKGROUND | FAITHFUL | Ergodicity of the Bernoulli shift. |
| `besselThreeMarginal` (+ `hTransformWeight`) | l.718-720 | BACKGROUND | FWDD | The weight `a_n 2^{-n} 1[a>0]` from `a_0 = 1` is a probability (it matches the paper's `μ_n`). The χ₃ density `√(2/π)x²e^{-x²/2}` is right. Only the marginal is stated, and this is noted. |
| `returnProbabilityPowerLaw` | l.884 | BACKGROUND | **SUSPECT (minor)** | Stated for all `p < 1`. To my knowledge, Gwynne–Sun's power law (with explicit exponent) is proved for `p ∈ (0,1/2)` (and `p = 0` is classical, `θ = 3`). The `p ∈ [1/2,1)` part is not covered by the citation. The paper's sentence is unqualified, so the Prop is literal, but it over-attributes. I could not re-check the GS range offline. |
| `fkPottsIdentity` | l.881 | BACKGROUND | FWDD | The Edwards–Sokal/FK identity with `β/2` per dart is correct, loops included. `IsPlanar` is unnecessary but harmless. "Critical" is not captured; this is documented. |
| `quadrangulationsToBrownianMap` | l.912 | BACKGROUND | **SUSPECT** | `uniformQuad n` is an *abstract field*, although the uniform quadrangulation law with graph metric scaled by `(9/(8n))^{1/4}` is concretely definable (U8 + uniform rooted maps + `GromovHausdorff.toGHSpace`). With both sides abstract the Prop has no content. The FAITHFULNESS NOTE only mentions the Brownian map being abstract, which is misleading. |
| `lqgHasCanonicalMetric` | l.912 fn. | OPEN PROBLEM | **SUSPECT** | `(I.lqgMetric γ).isSome` for an abstract `Option` field is vacuous by construction: the instantiator decides the answer. There is no FAITHFULNESS NOTE on `BrownianMapInterface` or on this definition. (Historical note: the problem was resolved after the paper, by Ding–Dubédat–Dunlap–Falconet and Gwynne–Miller.) |
| `brownianMapIsLQG` | l.912 | CONJECTURE | FWDD | `lqgMetric (√(8/3)) = some brownianMap`. The constant is right. It is an abstract placeholder (and was later proved by Miller–Sheffield). |
| `kpzFormula` | l.910 | BACKGROUND | FWDD | `x = (γ²/4)Δ² + (1-γ²/4)Δ` is correct. Fully abstract (definitional for a suitable interface); flagged in the definition, not in the structure. |
| `matingOfTrees` | l.918-921 | BACKGROUND | FWDD | It uses the same parameter map as `dms_parameters`. The (𝒟,𝒞) coordinates make the components independent with variance ratio `α = 1-2p`, which is consistent with `Corr(L,R) = -cos(4π/κ)`. The constant `c` absorbs the area normalization. `drivingLaw` is abstract, which is flagged. |
| `GHConvergesTo`, `FKConvergesTo`, `empirical`, `hTransformEnd` (infra) | – | – | FAITHFUL | Standard. |

Totals for the 19 claim Props in `Conjectures.lean`: **FAITHFUL 3, FWDD 12, SUSPECT 4, WRONG 0**.
The 3 FAITHFUL are `bottlenecksAtCritical`, `cramerFinite` and `shiftInvariantZeroOne`. The 4 SUSPECT are `branchedPolymerTransition`, `returnProbabilityPowerLaw`, `quadrangulationsToBrownianMap` and `lqgHasCanonicalMetric`. Infrastructure definitions are not counted.

No conjecture is mislabelled as a theorem or vice versa. Everything in `Conjectures.lean` is a `def … : Prop`, and the provable consequences are theorems in `Statements3`. The two "CLAIM (heuristic)" items are understated rather than overstated: both are rigorous-level assertions in the paper.

## 2. Suspect or wrong items: details and recommended fixes

**S1. `numLoops_eq_components` (l.848).** The paper's claim is structural: each non-root loop is the outer boundary of exactly one cluster (cluster inside) or one dual cluster (dual cluster inside), and every cluster and dual cluster has a unique outer-boundary loop, with `L₀` special. The Lean states only the resulting count. That count is correct and is the part used by the U12 table.
*Fix:* add a FAITHFULNESS NOTE ("only the count is stated; the loop ↔ cluster bijection and the inside/outside dichotomy are not"), or state the bijection combinatorially. For example, for each loop `L ≠ L₀`, all diagonal darts of the triangles of `L` on one side belong to a single component of `T` or of `T'`, giving a bijection {loops ≠ L₀} ≃ (components(T) ⊕ components(T')) minus one of each. Also add the omission to `claims_not_stated.md`.

**S2. `branchedPolymerTransition`.** The normalization of the graph distance depends on the phase and on `γ(p)`, but `metricOf` is `p`-independent.
*Fix:* make `metricOf : unitInterval → ℕ → List Sym → GHSpace`, or better, take the unrescaled metric (definable concretely) and quantify `∃ a_n → 0` (scaling sequence) per `p`. Also tie `γ` to `p` for `p < 1/2` (`γ = √(16/κ)` with `p = √q/(2+√q)`) instead of `∃ γ`.

**S3. `quadrangulationsToBrownianMap`.** Make `uniformQuad` concrete: the law of `toGHSpace` of `(V(Q(M)), (9/(8n))^{1/4} d_{gr})` for a uniform rooted planar map `M` with `n` edges. Keep only `brownianMap` abstract, and correct the FAITHFULNESS NOTE. As written, the Prop is an assertion about two arbitrary measures.

**S4. `lqgHasCanonicalMetric`.** As an `Option` field the open problem is erased, because the instantiation decides it. Either drop it, or mark it explicitly "placeholder, vacuous for any instantiation". A meaningful version needs the LQG measure or field plus the approximating distances (e.g. Liouville first-passage percolation) as interface data, with existence and non-triviality of the limit as the Prop. Add FAITHFULNESS NOTEs to `BrownianMapInterface`, `LoopSpace`, `MetricInterface` and `KPZInterface`: the file header promises them, but these structures lack them.

**S5. `returnProbabilityPowerLaw`.** Restrict to `p ∈ [0,1/2)` (the GS regime, plus `p = 0`), or add a note that the range `p ≥ 1/2` is beyond the cited result. Optionally state the GS exponent.

**Remarks (not counted as suspect):**
* **R1** `phase_transition`: for `p < 1/2` only `Var 𝒟_n / n → 1-2p` is stated. That alone does not exclude `𝒟_n/√n → 0` in probability. The non-degenerate limit is in T1 (`brownianlimit`), so this is fine overall; adding `¬ TendstoInMeasure … maxAbsD …` for `p < 1/2` would make the "iff" of l.350 explicit.
* **R2** `explored_simply_connected`: the `χ = 1` clause is redundant given parts 1-2. Edge-connectivity of `U_k` and of its complement already forces `H₁(Ū_k) = 0` by Alexander duality, and `π₁ = 0` because compact planar polyhedra have free fundamental group. So the proxy is mathematically sufficient. The docstring's item 2 ("so both `U_k` and its complement are connected") is an inference the reader has to make; it is correct. It would be cleaner to state the complement connectivity explicitly, or to state that the boundary of `U_k` is a single closed walk, which is closer to "disk".
* **R3** `triangulation_spec` does not itself assert that deleting the diagonal darts gives back `Q`'s rotation. This is true by inspection of `triSigma` (verified), so it is not a gap in the definition, but it could be added as a clause.
* **R4** `explored_boundary_eq_stack`, part 1: the docstring says "every vertex of `T` other than the root is one hamburger", but only injectivity is stated. Surjectivity follows by counting (`#H = |T̃|/2 = V-1`), which a reader has to supply. Consider adding the bijection explicitly.
* **R5** `contours_identical` adds nothing beyond `phase_transition` and two pointwise identities. That is fine, but the "converge to identical CRTs" content (each contour → `B²/2`, two-sided) could at least be stated via T1.
* **R6** `tour_triangles` / `mullinWord`: the paper's orientation convention ("V on the left, F on the right", root `e_0` "next clockwise") is not stated; the reflection caveat at `mullinWord` covers it.

## 3. Definitions/interfaces review

* **`CombMap.tri` / `triSigma`.** Correct. At a vertex of `M`, the `T`-dart `inr(σe)` sits between Q-darts `inl e` and `inl σe`, which is exactly where the M-edge `σe` lies. At a face vertex, the dual dart `inr e` (for `e ∉ T`) sits between `inr e` and `inr(σ⁻¹αe)`, the two Q-edges flanking edge `e` on that face. `α_tri = quad.α ⊕ M.α`, so the diagonal of `{d,αd}` is `{inr d, inr αd}` and joins `vertex(d)`–`vertex(αd)` (for `T`) or `face(αd)`–`face(d)` (for `T'`). The face computation in §1 confirms that each diagonal lies inside the quadrilateral of its own edge, so `tri T` is the paper's `T ∪ T' ∪ Q`.
* **`stepTri`, `explored`, `exploredVerts/Edges/Boundary/Interior`, `exploredEuler`.** These are correct encodings of the closed 2-complex `Ū_k` (vertices, edges and faces of its triangles) and of the topological boundary and interior (a vertex is a boundary vertex iff some incident triangle is unexplored). `rootVert` and `dualRootVert` are the endpoints of `e_0`. `burgerVert` is the new endpoint reached by the step, as the paper describes.
* **`edgeGraph`.** The simple graph of `T`-edges on σ-orbits (loops dropped). `SimpleGraph.dist` is the tree distance because `T` (and `T'` on `M.dual`) is a spanning tree.
* **`hContour`, `cContour`.** Height processes of the tree and dual tree along the exploration. This identification is justified by `tree_distance_walk` in finite volume.
* **`pmOneLaw`, `diagStepLaw`, `fairBurgerLaw`.** Correct.
* **`exampleWord`, `exampleBackward`, `figureTreeWord`, `figureLoopsWord`.** Transcribed correctly (checked letter by letter and by script).
* **`MapsInvariance`.** `RIso` is an equivalence (refl, symm, trans proved), and the quotient lift is well defined via `encodes_of_riso` plus uniqueness. There is no junk-value loophole: `wordOf` uses `encodes_existsUnique`, and the length and `w̄ = ∅` fields are proved.
* **Conjecture interfaces.**
  * `SurfaceSpace`, `LQGCLESpace`, `LoopSpace`, `MatingInterface`, `KPZInterface` are honest placeholders. Each conjecture or background Prop built on them is trivially satisfiable (or falsifiable) by a degenerate instance. The header says so explicitly, so they are not misleading as long as nobody quantifies `∃ E, …`.
  * `MetricInterface` is defective (S2).
  * `BrownianMapInterface` abstracts a concretely definable object (S3) and makes `lqgHasCanonicalMetric` vacuous (S4).
  * Four structures lack the FAITHFULNESS NOTE that the header promises (`LoopSpace`, `MetricInterface`, `BrownianMapInterface`, `KPZInterface`).

## 4. `claims_not_stated.md`

Overall it is accurate, and the listed exclusions are reasonable (interpretations, Bernardi's construction, and results about objects not defined in Mathlib). The proof-internal list is correct as far as I checked: §3.1 optional stopping is covered by V2-V6; the excursion i.i.d. structure by `excursion_decomposition`; `E[K] = ∞` and the `p`-independence by `lintegral_Ktime` and `cnt_law`.

Claims that are in neither the Lean files nor this file, and could have been stated or listed:
1. **l.848**: the loop ↔ cluster/dual-cluster correspondence and the two loop types (only the count is stated; see S1).
2. **l.329**: "if `p = 1`, every time `𝒞_n` decreases it backtracks along `X(-∞,n)`, and every time it increases the change in `𝒟_n` is a coin toss". This is precise and easy to state: a.s. each order removes the top burger, and burger types are i.i.d. independent of the count walk. It is not listed; the file lists only the "Brownian snake" analogy and the "averages" sentence from l.329.
3. **l.843**: "the second triangle of a fictional quadrilateral corresponds to consumption of the top burger". It is covered implicitly by `encodes_existsUnique` (`mullinWord Tt = resolveWord w` with `w̄ = ∅`), but neither file says where it is covered.
4. **l.906**: "`X(-∞,n)` corresponds to a branch of the tree and `X(n,∞)` to a branch of the dual tree". It is partly covered in finite volume by `explored_boundary_eq_stack`; worth a line.
5. **l.890**: the Cramér-based concentration under conditioning (proof-internal for U15). It should appear in the proof-internal list next to l.886.
6. **l.808 / l.810**: the orientation and rooting conventions ("V on the left", "next clockwise") are only mentioned in the `mullinWord` note.

Mischaracterizations or inconsistencies:
* §4 ("false as written: none beyond `NOT_FORMALIZED.md`") omits the odd-`n` problem of e.logprobtozero (l.883: `log 0` for odd `n`, handled in the `logprobtozero` note) and several plain typos: l.808 "from `e_0`" should be "from `e`"; l.810 "`e_2`" should be "`d_2`"; l.846 "`W̄ = 0`" should be "`∅`"; l.378 "`X(0) = 0`" should be "`X(0) = F`". These are harmless, but the "none" claim is not literally right.
* `NOT_FORMALIZED.md` is now stale and contradicts the new files. It still says the U9 triangulation and the l.814 `U_k` claims are "never stated", and that the Mullin word / lattice-walk agreement "is not stated as a lemma", but `tree_distance_walk` now states it. It should be updated to point to `Statements3.lean`.
* Row 562 and Row 881 correctly point to `Conjectures.bottlenecksPositiveFraction` and `fk_selfdual_law` / `fkPottsIdentity`.

## 5. Summary counts

* `Statements3.lean` (27): FAITHFUL 16, FWDD 10, SUSPECT 1 (`numLoops_eq_components`, documentation only), WRONG 0.
* `MapsInvariance.lean` (5 items): FAITHFUL 5.
* `Conjectures.lean` (19 claim Props): FAITHFUL 3, FWDD 12, SUSPECT 4 (`branchedPolymerTransition`, `quadrangulationsToBrownianMap`, `lqgHasCanonicalMetric`, `returnProbabilityPowerLaw`), WRONG 0.
