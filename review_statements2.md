# Independent review of `SheffieldHamburger/Statements2.lean`

Reviewer scope: the 44 theorems in `Statements2.lean`, the definitions they use (in `Statements2.lean` and
`Defs.lean`), checked against `source/hamburger.tex` lines 293-351, 459-586, 757-760 and 787-900, plus l.139-148
(the planar map / quadrangulation correspondence that U8 refers to). Nothing was compiled and no Lean file was edited.

Method:
* I read the paper passages, then each statement and every definition it uses, and checked the junk values and edge cases.
* **Independent brute force (Section 4).** I wrote a new Python checker
  (`/private/tmp/claude-501/-Users-shrey-Library-Application-Support-Claude-scratch-workspaces-943511b9-90d7-42fd-b322-e653ff2d356b-d11063db-c603-46c7-ad3e-94b5887f4fbf-scratch-2026-11-25-5dadd4/333dafde-6f4e-44e0-9b98-2b419492772d/scratchpad/check.py`).
  It transcribes the Lean definitions literally: `IsPlanar`, `dual`, `quad`, `tour`, `mullinWord` (including the
  "first visit" test), `matchRun`, `resolveWord`, `flippedAt`, `EncodesVia`, `numComponents`, `numLoops`,
  `matchCount` and `RIso` (rooted maps are compared through a canonical BFS labelling from the root). I did not reuse
  `tools/maps.py`. The checker covers **all rooted planar maps with n ≤ 4 edges**. For n = 1..4 it finds 2, 9, 54
  and 378 rooted maps, which are the correct counts.
* **Random test.** The deterministic identity `count_ordH_reduce_append` was tested on 200 000 random word pairs.

Brute-force results, for every n ≤ 4 (Lean definitions taken literally):

| check | n=1 | n=2 | n=3 | n=4 |
|---|---|---|---|---|
| `dual` planar, `quad` planar, all `Q`-faces of degree 4, `#F(Q)=E`, `#V(Q)=V+F` | ok | ok | ok | ok |
| tour is one cycle of length 2n (spanning tree) | ok | ok | ok | ok |
| Mullin word: no F, reduces to ∅ | ok | ok | ok | ok |
| `mullinWord_match_iff` (stack matching = the two darts of an edge) | ok | ok | ok | ok |
| dual complement is a spanning tree of `M'` | ok | ok | ok | ok |
| Mullin bijection (classes vs words in {C,H,c,h}) | 2=2 | 10=10 | 70=70 | 588=588 |
| number of spanning trees `Tt` with `EncodesVia r T Tt w` for some `w`, per `(M,r,T)` | always 1 | always 1 | always 1 | always 1 |
| generalized bijection (classes `(M,r,T)` vs words in Θ with `W̄=∅`) | 4=4 | 36=36 | 432=432 | 6048=6048 |
| corrected U12 table (all 7 rows), failures | 0 | 0 | 0 | 0 |
| paper's literal rows 4-5 (components), failures | 2/4 | 22/36 | 290/432 | 4292/6048 |
| `numLoops = 1 + #F` (so the U13 exponent is `#loops − 1`) | ok | ok | ok | ok |

## Verdict table

FWDD = FAITHFUL WITH DOCUMENTED DEVIATION. In every FWDD row I checked the FAITHFULNESS NOTE and found it correct.

| # | theorem | paper label / line | verdict | one-line reason |
|---|---|---|---|---|
| 1 | `window_burgers_eq_pastStack` | U3, l.295, l.309 | FAITHFUL | Deterministic and stronger than the text. `pastStack` is exactly `{k ≤ n : φ(k) > n}` with `+∞` handled correctly. True for every `X`. |
| 2 | `window_orders_eq_futureQueue` | U3, l.307-309 | FAITHFUL | `futureQueue` is `{k ≥ m : φ(k) < m}`, with `-∞` counting as `< m`. The orders of `X(m,n)` are exactly these. |
| 3 | `window_stacks_monotone` | U3, l.309, l.237 | FAITHFUL | Burger stack grows by suffix as `m` decreases; order stack grows by prefix as `m` increases. Edge cases (`m > n`) are fine. |
| 4 | `infinite_stacks_ae` | U3, l.298 | FAITHFUL | Infinitude of `X(-∞,n)` is l.298. Infinitude of `X(n,∞)` is implicit (l.309, "indexed by the positive integers"). Both are true. |
| 5 | `pastStack_limit` | U3, l.309 | FAITHFUL | `reverse[i]?` = i-th from the top. `Nat.nth` gives the i-th largest index. Eventually equal as `m → -∞`. |
| 6 | `futureQueue_limit` | U3, l.309 | FAITHFUL | Same as #5 for the order queue. |
| 7 | `record_times_finite_ae` | U5, l.472 | FAITHFUL | Recurrence of SRW. "∀ m, a.s." is equivalent to "a.s. ∀ m" (countable). |
| 8 | `Eright_one_eq_excursion` | U5, l.463, l.474 | FAITHFUL | `R_1 = K+1`, so `E_1 = X(1,K) = E`. |
| 9 | `excursion_decomposition` | U5, l.474 | FAITHFUL | Mutual independence of the pairs plus product marginals gives exactly "V's with the stated laws, E's i.i.d. with the law of E, all independent". The V-laws `(1/2,1/2)` and `((1-p)/2,(1-p)/2,p)` are right. |
| 10 | `record_blocks_eq` | U6, l.505-506 | FWDD | The `R_0 = 0` correction (paper: `R_0 = -1`) is right, since `X(R_0+1,R_1)` must be `X(1,R_1)`. `L_0 = -1` is kept, correctly. |
| 11 | `LR_blocks_iid` | U6, l.505-507 | FAITHFUL | The i.i.d. claim is implicit ("as in the cases above", l.507). Block indexing checked. |
| 12 | `O_blocks_iid` | U6, l.502 | FAITHFUL | Conditional on `O_1 < ∞` a.s., as in the paper. Renewal is valid because the burgers to the right cannot fill orders to the left. |
| 13 | `B_blocks_iid` | U6, l.503 | FAITHFUL | Mirror of #12. |
| 14 | `LH_blocks_iid` | U6, l.507, l.537 | FWDD | The `j → m` typo fix and the conditioning on `L^H_1 < ∞` are both right. "No h or F orders" follows from orders(ū) being a prefix of orders(\overline{uv}). |
| 15 | `RH_blocks_iid` | U6, l.508, l.546 | FWDD | As #14. "Block has only C burgers" is the right analogue (burgers of v̄ form a suffix). |
| 16 | `no_flex_at_left_record` | implicit at l.526 | FAITHFUL | Checked by hand: at a left record, every prefix `X(-j,k-1)` has positive count, so every F is filled. |
| 17 | `count_ordH_reduce_append` | e.deltahm general form, l.526 | FAITHFUL | Correct deterministic identity. Hypothesis "no F in v̄" is needed and present. Random test: 0 failures. |
| 18 | `deltahm` | e.deltahm, l.526 | FWDD | Exactly `H(m)=max(H(m-1)-h_m,0)+o_m` with `u = V_{-m}E_{-m}`, `v = X(-L_{m-1},0)`. The extension to `m = 1` (where `H(0)=0` from the empty window) is correct. |
| 19 | `finiteexpectationequivalence` | L6, l.512 | FWDD | The added "a.s. `L^H_1`, `R^H_1` finite" is necessary because the junk value `Nat.nth … = 0` would otherwise make items 2-3 spuriously finite. It is implicit in the paper. |
| 20 | `stackfraction` | L7, l.551 | FAITHFUL | All parts match, including `a=b` and the `p=1` exception. At `p=0` the hypothesis `E|E|<∞` is false (l.750), so "positive if p<1" causes no trouble. |
| 21 | `bottleneck_finite` | P4, l.564 | FAITHFUL | `bottleneckSet` matches items 1-3 (`m_-<0<m_+`, `K>0`). The junk value 0 is harmless because a.s. non-emptiness is a separate conjunct. |
| 22 | `generalization` | R1, l.757 | FWDD | Note is correct ("arbitrary" read as `Valid`, `A_0` normalized). **Caveat (paper-side):** see item S1 below. |
| 23 | `quad_isPlanar` | U8, l.791 | FAITHFUL | Checked by hand (face orbit `inl d → inr σ⁻¹αd → inl αd → inr σ⁻¹d`) and by brute force n ≤ 4. |
| 24 | `quad_injective` | U8, l.148 | FAITHFUL | True: an isomorphism fixing an `inl` root preserves sides by connectivity, and `α = (σ_Qα_Q)²` on the `inl` side. |
| 25 | `quad_surjective` | U8, l.148 | FAITHFUL | Checked the explicit inverse by hand: `σ_M = σ_Q|`, `α_M = φ_Q²`, `inr d ↦ α_Q d`. The bipartite hypothesis is redundant for planar quadrangulations but harmless. Rooting at any dart is the standard Tutte convention. |
| 26 | `dual_isPlanar` | U9, l.791 | FAITHFUL | Brute-force ok. |
| 27 | `dual_spanningTree` | U9, l.808 | FAITHFUL | Uses the dual's own rotation `σα`. Brute-force ok. |
| 28 | `tour_single_cycle` | U9, l.808 | FWDD | The note is right that the triangulation `T∪T'∪Q` is not built. The tour is the correct combinatorial surrogate: dart d ↔ corner (σ⁻¹d, d); triangle (v,w,face) if d∈T, else (v,f₁,f₂). |
| 29 | `mullinWord_spec` | U10, l.810-812 | FWDD | Relies on the documented re-definition of the word (first/second visit instead of the lattice walk). The note's equivalence claim is correct for a contour started at the root corner. |
| 30 | `mullinWord_injective` | U10, l.812 | FWDD | Brute force n ≤ 4. |
| 31 | `mullinWord_surjective` | U10, l.812 | FWDD | `n ≥ 1` is documented. Brute force n ≤ 4. |
| 32 | `mullinWord_match_iff` | U10, l.814 | FWDD | Brute force n ≤ 4 (all i, j). |
| 33 | `encodes_existsUnique` | U11, l.846 | FWDD | `Encodes` is the graph of the decoding map (documented). The paper's canonical loop-merging construction of `T̃` (l.828-834) is not formalized. It is pinned down indirectly: if decoding is bijective, its inverse is unique. Exactly one `Tt` per `(M,r,T)` for n ≤ 4. |
| 34 | `encodes_surjective` | U11, l.846 | FWDD | `n ≥ 1`. Brute force ok. |
| 35 | `encodes_injective` | U11, l.846 | FWDD | Brute force ok. See item M1 below on iso-invariance. |
| 36 | `encodes_spanningTree` | U11, l.843 | FAITHFUL | `Tt = T`, no F. Immediate. |
| 37 | `encodes_statistics` | U12, l.853-870 | FWDD | Row swap (components) **independently confirmed**: 0 failures for the corrected table, and the paper's rows 4-5 fail (e.g. the bridge with `T=∅` has word `HF` and 2 components). The Euler argument in the note is correct. |
| 38 | `prob_segment_eq` | U13, e.pell l.878 | FAITHFUL | n burgers and n orders, so the product formula is right. `n - ℓ` (ℕ) is fine since `ℓ ≤ n`. |
| 39 | `fk_weight_word` | U13, e.pell l.878 | FAITHFUL | Ratio `(p/2)/((1-p)/4) = 2p/(1-p)`. `∃ c` comes before `∀ w`. Not vacuous: c = 0 and c = ∞ are both impossible. |
| 40 | `fk_weight_map` | U13, e.pell l.878 | FWDD | Exponent `#loops − 1 = #F` **independently confirmed**. The paper's "ℓ loops ↔ ℓ F's" is off by one. That only matters at `p = 0`, where the paper's literal weight is 0 for every map. |
| 41 | `p_eq_iff_sqrt_q` | U13, l.879 | FAITHFUL | Algebra is correct. The `p = 1` case is handled (both sides false). |
| 42 | `sqrt_pow_eq_rpow` | U13, l.879 | FAITHFUL | True for `q ≥ 0`, including `q = 0, ℓ = 0`. |
| 43 | `logprobtozero` | U14, e.logprobtozero l.883 | FWDD | Restricting to even n is right. Lean's `Real.log 0 = 0` junk would only help if the probability were 0, and it is positive for every m ≥ 1, so there is no loophole. |
| 44 | `infinite_volume_limit` | U15, l.892 | FWDD | Annealed cylinder convergence is convergence in law on `Θ^ℤ`, since cylinders are convergence-determining for a finite alphabet. The boundary convention is documented and harmless. |

**Totals: FAITHFUL 26, FAITHFUL WITH DOCUMENTED DEVIATION 18, SUSPECT 0, WRONG 0.**

## Suspect or wrong items

None of the 44 statements is SUSPECT or WRONG. I found no quantifier error, missing hypothesis, wrong constant,
off-by-one or junk-value loophole that makes a statement vacuous or false. Below are the points that come closest,
each with a recommended action.

**S1. `generalization` (R1) at p = 1/2: faithful to the paper, but the paper does not support it.** The remark
claims the arbitrary-`S₀` conclusion for `p ≤ 1/2`. Its justification is that `#F` in `X(1,n)` is `o(√n)`, which by L7
holds when `E|E| = ∞`. The paper proves `E|E| = ∞` only for `p < 1/2` (l.750); the sentence that would cover
`p ≤ 1/2` is commented out (l.484). If `E|E| < ∞` held at `p = 1/2`, then an `S₀` with long monochrome blocks on top
would give a drift of order √n in `𝒟`, and the `p = 1/2` case of the Lean statement would be false.
*Recommendation:* add a sentence to the FAITHFULNESS NOTE saying that the `p = 1/2` case rests on `E|E| = ∞` at
`p = 1/2`, which the paper does not prove. Optionally, split the case off as `(p:ℝ) < 1/2` plus a separate
conjecture for `p = 1/2`.

**M1. The "bijection on isomorphism classes" lacks the invariance half (minor, true by transport).**
`encodes_existsUnique` (one word per concrete `(M,r,T)`), `encodes_injective` (same word ⇒ isomorphic) and
`encodes_surjective` together do not literally say that isomorphic `(M,r,T)`, `(M',r',T')` get the *same* word. That
holds because every definition is invariant under relabelling darts, but it is not stated. The same applies to
`mullinWord`.
*Recommendation:* add `encodes_of_riso : RIso M r T M' r' T' → M.Encodes r T w → M'.Encodes r' T' w` and the
analogue for `mullinWord`. With these, the three statements really are a bijection between isomorphism classes and
words.

**M2. The canonical construction of `T̃` (l.828-834) is not formalized.** The Lean statements prove that the
*decoding* map (resolve F → Mullin-decode → flip) is a bijection. Since a bijection has a unique inverse, this pins
down the encoding, but nothing states that the paper's loop-merging procedure (components `C_j`, last adjacent triangle
`A_j`, fictional edges) computes that inverse. Neither does anything state the paper's claim (l.843) that each
fictional quadrilateral's second triangle consumes the top of the stack. In Lean that claim is hidden inside the
condition `resolveWord w = mullinWord Tt`. This is acceptable and partly documented (`Encodes` docstring).
*Recommendation:* add a sentence to the U11 note.

**M3. Section 4 claims that are not stated.** (No action is strictly needed.)
* `U_k` is simply connected; its outer boundary vertices are the stack (l.814).
* Non-root vertices of `T` ↔ hamburgers (l.814).
* Loops have an inside and an outside, and come in two types (l.848).

## Definitions review

### Section 3 definitions (`Statements2.lean`, plus `Defs.lean`)
* `pastStack` and `futureQueue` follow l.295/l.307, with the `±∞` conventions of `phi` handled correctly (`none` for a
  burger means `+∞`, for an order `-∞`). `pastStackSeq` and `futureQueueSeq` use `Nat.nth` on the shifted
  predicate. They are junk only if the set is finite, which is a null event (#4).
* `Rtime`/`Ltime` use raw counts `cntW (segment …)`. This is legitimate because the count is invariant under reduction
  and under `X ↦ Y`. `R_0 = 0` and `L_0 = -1` are right (see #10).
* The definitions `Vright`/`Vleft`/`Eright`/`Eleft`/`recordPair`/`burgerUnifLaw`/`recordOrderLaw` are all correct.
* `Opred`, `Bpred`, `IsLeftRecord`, `IsRightRecord`, `LHpred`, `RHpred` match l.502-508 after the `j → m` typo fix.
* The junk value 0 of `Nat.nth` matters only in L6, and there it is neutralized by the added a.s.-finiteness
  conjuncts. This was the one place where a loophole was possible, and it is closed.
* `bottleneckSet` matches l.565-569 exactly.
* `AfromInt` and `rescaledPathFrom` are correct for `t ≥ 0`: `interpSum` with `a 0 = 0` reduces to the
  piecewise-linear interpolation.
* `EStack.WellBalanced` matches l.758.

### Section 4: combinatorial planar maps (this is where scepticism was warranted)

**What the model gets right.**
* **Maps.** A rooted planar map is `(D, σ, α, r)` with
  - `α` a fixed-point-free involution,
  - `⟨σ,α⟩` transitive,
  - `V − E + F = 2`, where faces are the cycles of `σα`.

  This is the standard combinatorial encoding of connected maps cellularly embedded in the oriented sphere, up to
  orientation-preserving homeomorphism. It agrees with the paper's "up to topological deformation" (l.139), and with
  multi-edges and loops allowed. Rooting at a dart = the paper's distinguished oriented edge. `RIso` (conjugacy of `σ`
  and `α`, root to root, subset to subset) is the right notion of isomorphism. Rooted maps have no nontrivial
  automorphisms, so counting classes is unambiguous. The brute-force counts 2, 9, 54, 378 match the known numbers of
  rooted planar maps.
* **Dual.** `M' = (σα, α)` is the standard dual: its vertices are the faces of `M`, and dual darts are identified with
  primal darts.
* **`Q(M)`.** Checked by hand. `inl d` is the corner `(d, σd)` at `v(d)`. `inr d` is the same corner seen from the
  face containing it. `σ⁻¹α` correctly rotates corners around a face. Its cycles are in bijection with the faces,
  because `(σ⁻¹α)⁻¹ = ασ` is conjugate to `σα`. The `Q`-face of the edge `{d, αd}` is the quadrilateral
  `v(d), f, v(αd), f'`. So `Q` is the paper's quadrangulation, "counted with multiplicity" as l.791 requires, and not
  its mirror image. The Euler check would fail otherwise.
* **Tour.** `tour T d = σ(d ∈ T ? αd : d)` is the correct exploration path. Dart `d` stands for the corner
  `(σ⁻¹d, d)`, i.e. the `Q`-edge crossed. If `e(d) ∈ T`, the path crosses the triangle `(v, w, face)` cut off by the
  `T`-diagonal. Otherwise it crosses `(v, f₁, f₂)` cut off by the dual diagonal. The cycles of the tour are the loops,
  and the brute force confirms `#loops = 1 + #F`.
* **Mullin word.** `H`/`h` at the first/second visit of a `T`-edge and `C`/`c` for non-`T` edges is equivalent to the
  paper's lattice walk `(d_T to root, d_{T'} to dual root)`. The tour starts at the root corner, so first visits are
  exactly the steps away from the root and the dual root. `H ↔ T` matches l.810 and l.814.
* **Generalized encoding.** `EncodesVia` is the decoding map of l.846, stated as a relation:
  - `w̄ = ∅`;
  - `resolveWord w = mullinWord Tt`, which forces each F to sit at the second visit of a flipped edge and to consume
    the top of the stack;
  - `T = Tt Δ (edges at F positions)`.

  I checked that `resolveWord` preserves the matching: an F consumes the top burger `b`, and an order of type `b` would
  consume the same burger. So "F matched to H/C" means the same thing in `w` and in the resolved word.
* **Counting statistics.**
  - `numComponents T` counts the components of the spanning subgraph `(V,T)`.
  - `M.dual.numComponents (univ \ T)` counts the dual clusters.
  - `numLoops T` counts the loops.
  - `matchCount` counts matches by symbol type.

  All four are the paper's quantities.

**What a topologist would object to (none of it makes a statement wrong).**
1. *Combinatorial ≠ topological by fiat.* The identification of `(σ,α)` with Euler characteristic 2 with a cellular
   embedding in `S²` is the classical Heffter–Edmonds–Ringel / Jordan–Schoenflies correspondence. It is not
   formalized, so "planar map" in Lean *is* the combinatorial object. The same goes for "loop": the paper's loops are
   curves on the surface with insides and outsides, while Lean's loops are cycles of the tour permutation. Nothing
   about Jordan-curve structure (inside/outside, two loop types, l.848) is available.
2. *The triangulation `T ∪ T' ∪ Q` and the region `U_k` are never built.* So statements like "`U_k` is simply
   connected" (l.814) and "the path never crosses `T` or `T'`" are not expressible as stated.
3. *Orientation conventions.* Whether `σ` turns clockwise is unspecified, and the corner attached to the root differs
   inside the file. `quad` attaches `inl r` to the corner `(r, σr)`, while the tour starts at the corner `(σ⁻¹r, r)`.
   The paper's `e₀` is "next clockwise from `e`". These conventions are related by fixed bijections (a reflection and/or
   a shift of corner). Every bijection and counting statement is insensitive to that, as the `mullinWord` note says
   correctly. But the specific word the Lean code assigns to the paper's Figure 4 map may be the mirrored or shifted
   one. A reader comparing with the word on l.810 should not expect a letter-by-letter match.
4. *The vertex map (n = 0) is excluded* by `α` being fixed-point-free and by connectivity requiring a dart. This is
   documented.
5. *Iso-invariance of `Encodes`/`mullinWord` is not stated* (M1). It is needed to read the three U11 statements
   literally as a bijection of isomorphism classes.
6. *Redundant hypotheses.* `EdgeClosed` in the injectivity and statistics statements, and bipartiteness in
   `quad_surjective`, are redundant. They are harmless.

**On the agent's two corrections (verified independently).**
* **U12 rows swapped: correct.** With the paper's own convention (H ↔ edges of `T̃`, l.810/l.814), the correct rows are
  `#comp(T) = 1 + #(F–H matches)` and `#comp(T') = 1 + #(F–C matches)`.
  - Smallest counterexample to the paper's rows: the one-edge bridge with `T = ∅`. The bridge must be in every
    spanning tree, so the word is `HF`, while `#comp(T) = 2`.
  - The brute force finds 0 failures of the corrected table and thousands of failures of the paper's rows for
    n ≤ 4.
  - One cannot instead fix the paper by flipping the `H`/`C` convention: that breaks rows 1, 2, 6 and 7 and l.814.
* **U13 exponent #F = #loops − 1: correct.** `#loops = 1 + #F` holds in every case enumerated. For `p ∈ (0,1)` the
  paper's exponent `ℓ = #loops` differs from `#F` by a constant factor, so proportionality is unaffected. At `p = 0`
  the paper's literal weight is identically 0, and only `#loops − 1` gives the correct law (uniform on tree-rooted
  maps).

The earlier `tools/maps.py` checker reaches the same conclusions as my independent re-implementation, now extended
to n = 4.
