# Independent review of `SheffieldHamburger/Statements.lean`

Scope: the 62 theorems in `SheffieldHamburger/SheffieldHamburger/Statements.lean`, checked against
`source/hamburger.tex` (l.174-760, plus l.810-812 for U10a). I also checked the definitions they use in
`SheffieldHamburger/SheffieldHamburger/Defs.lean`. I did not compile or edit anything.
Where I could, I sanity-tested definitions with small Python simulations. They are a direct transcription of
`reduce`, `reduceRight`, `matchRun`, `IsMatch`, the four-case characterization, and `EStack.step`/`pathX`/`le`
(see "Executable checks" at the end).

Verdict key: **F** = faithful; **FD** = faithful with documented deviation (note checked);
**S** = suspect; **W** = wrong.

## Verdict table

| # | Lean name | Paper label / line | Verdict | Reason |
|---|-----------|--------------------|---------|--------|
| 1 | `reduce_eq_of_conGen` | p.reducedword proof, l.217 | F | `G` is `PresentedMonoid Rel`, which is exactly `conGen Rel`. `Rel` encodes the four fulfilment relations and the two commutation relations correctly (l.183-185). |
| 2 | `reduce_toWord` | l.217 ("W̄ = W for reduced W") | F | Matches. `Reduced` lists orders and then burgers. |
| 3 | `toG_reduce` | l.193 (existence) | F | W̄ ≡ W in `G`. |
| 4 | `isReducedWord_iff` | l.185 | F | `IsReducedWord` reads "no burger to the left of an order" (via the contrapositive "burger at i<j implies burger at j"). This is the paper's definition. |
| 5 | `existsUnique_reducedWord` | p.reducedword, l.189 | F | Literal statement. |
| 6 | `bijective_toG_toWord` | p.reducedword, l.190 | F | One-to-one correspondence. |
| 7 | `reduceRight_eq_reduce` | l.221-237 | F | `stepLeft` cancels the leftmost fillable order, as the paper says. Confirmed on 4000 random words, and on the paper's table (X(-8,0) = CHH). |
| 8 | `orders_prefix_reduce_append` | l.237 | F | The order stack only grows on the right. Simulated. |
| 9 | `burgers_suffix_reduce_append` | l.237 | F | The burger stack only grows on the left. Simulated. |
| 10 | `isMatch_iff_finMatch` | l.249 | F | Links the "least n" characterization to the "day in the life" definition for any window `[m',n'] ⊇ [m,n]`. The 0-based offsets are correct. Simulated. |
| 11 | `isMatch_congr` | l.249 | F | The match does not depend on X outside `[m,n]`. |
| 12 | `isMatch_unique` | implicit in l.249 | F | `φ` is well defined (burger side). |
| 13 | `isMatch_unique_left` | implicit in l.249 | F | `φ` is well defined (order side). |
| 14 | `isMatch_iff_cases` | l.251-260 | F | All four cases are correct: H/h with only C,c in the middle; C/c with only H,h; H/F with only c; C/F with only h. Simulated against `IsMatch` and the finite matching on all pairs of 4000 random words: 0 mismatches. |
| 15 | `reduce_toWord_eq_unmatched` | p.finiteunmatched, l.290 (finite form) | F | Unmatched orders in order of appearance, then unmatched burgers. Simulated. |
| 16 | `window_toWord_eq_unmatched` | p.finiteunmatched, l.290 | F | General window `[a,b]`. "φ(k) ∉ [a,b]" is encoded as "no l ∈ [a,b] matched to k", which also covers φ = ±∞. |
| 17 | `allmatched` | p.allmatched, l.279 | F | A.s. every m has a finite match and φ is an involution. |
| 18 | `Cwalk_zero_Dwalk_zero` | andef, l.323 | F | 𝒞₀ = 𝒟₀ = 0. |
| 19 | `walk_sub_walk` | andef, l.323 | F | Increment identity for all n ∈ ℤ. I checked the two-sided `walk` by hand, including n = 0 and n < 0. |
| 20 | `Cwalk_eq_couSeg` | l.323 | F | 𝒞_n = cou(Y(1,n)) for n ≥ 0 and −cou(Y(n+1,0)) for n < 0. Reduction preserves the count, so this is true deterministically. |
| 21 | `Dwalk_eq_disSeg` | l.323 | FD | The `hY` hypothesis (no unresolved F in range) is harmless. The note's justification overstates the need, though: see item S-1. |
| 22 | `reduce_segment_Y` | l.318-319 | F | "Y(a,b) is X(a,b) with each F replaced." This is stated via the unmatched description and is true deterministically, including the junk case (an unmatched F stays F on both sides). |
| 23 | `interpSum_eq_linInterp` | (infrastructure) | F | I checked by hand for t ∈ [0,L] and t ∈ [−L,0], including integer and non-integer t. |
| 24 | `rescaledPath_apply` | l.334 (`ε A_{t/ε²}`) | F | The horizon ⌈T/ε²⌉+1 covers \|t/ε²\| ≤ T/ε². |
| 25 | `measurePreserving_swapSeq` | used at l.388, l.754 | F | `symLaw` is swap-symmetric. |
| 26 | `measurePreserving_shiftSeq` | stationarity, used throughout | F | Shift by +1 under an i.i.d. product measure. |
| 27 | `brownianlimit` | t.brownianlimit, l.333 | FD | α = max(1−2p,0) ✓. The limit is (B¹_{αt}, B²_t) in the coordinate order (𝒟, 𝒞) ✓. Time scaling ε A_{t/ε²} ✓. Independence of the BMs ✓. Weak convergence is over all bounded continuous F on C([−T,T],ℝ²) ✓. `IsBrownianReal` includes a.s. continuity, so `bmLimitPath` is not stuck at its junk value 0 ✓. The two-sided extension and "all realisations" are documented and reasonable. |
| 28 | `first_burger_word` | item 1, l.381 (list form) | F | True deterministically (checked via the `stepLeft` argument). It is a helper version of item 1. |
| 29 | `diswordlength` | e.diswordlength, l.381 | F | \|X(−J,−1)\| = \|𝒟(−J,−1)\| = 2 − 𝒞(−J,−1), on {J < ∞}. Deterministic, with the hypothesis making the `sInf` a genuine minimum. |
| 30 | `Jtime_finite_ae` | l.365 (implicit) | F | J < ∞ a.s. |
| 31 | `chi_mem_Icc` | e.chidef, l.382 | F | χ < ∞ and χ ∈ [1,2]. Finiteness of `chiE` is asserted, which makes the use of `toReal` sound. |
| 32 | `chi_eq_two_iff` | e.chi2, l.386 | F | `tailC n` = E[𝒞(−n,−1) 1_{J>n}]. |
| 33 | `integral_disSeg_J` | e.zeroexpdis, l.388 | F | Integrability plus zero mean. |
| 34 | `tailD_tendsto_of_chi_eq_two` | e.disJ, l.390 | F | Literal. |
| 35 | `integral_disc_mul_disSeg_J` | e.disexp, l.391 | F | E[𝒟(0)𝒟(−J,−1)] = −χp/2, with 𝒟(0) = disc(Y(0)). |
| 36 | `tendsto_integral_disc_mul_disSeg` | e.varwithpast + item 7, l.396/401 | F | Stated in the "contingent on tailD → 0" form that item 7 (l.401) asserts. The literal e.varwithpast (χ = 2) follows from this plus #34. |
| 37 | `var_of_tailD` | e.varwithpast2, l.405 | F | Var 𝒟_n = n − χpn + o(n). |
| 38 | `p12` | e.p12, l.400 | F | Literal. |
| 39 | `chivalue` | e.chivalue, l.406 | F | 1 − χp = 0, χ = 1/p, p ≥ 1/2. At p = 0 the junk value 1/0 = 0 is harmless because χp = 1 rules p = 0 out. |
| 40 | `chigives` | l.chigives, l.412 | F | Literal. |
| 41 | `pchivariance` | l.pchivariance, l.366 | F | Uses the table's limit form n⁻¹ Var → const, which is equivalent to the "+o(n)" form. |
| 42 | `wald` | l.finitelystoppedexpectedsum, l.428 | FD | The 0-based index shift is correct: `Z i` = Z_{i+1}, and the stopping condition {T ≤ n} ∈ σ(Z_1..Z_n) is right. ℕ-valued T loses nothing. The identity from eqn::stoppingtotal is added. The note is accurate. |
| 43 | `foster_lyapunov` | l.finiteexpectationtozero, l.437 | FD | The typo fixes are correct: conditioning on Z_1..Z_n, (1−δ)^{k−1}, and β = (b+c)/c. The integrated, `lintegral` formulation is equivalent to the conditional one: take A ∩ {𝒵_n ≤ M} to avoid ∞ ≥ ∞. Relaxing `<b` to `≤b` strengthens the statement. I re-derived the corrected lemma and it is true. See S-3 for one cosmetic point. |
| 44 | `excursion_no_flex` | U4 item 1, l.465 | F | Deterministic on {K < ∞}, which is stronger than "a.s.". The paper's inductive argument works pointwise. |
| 45 | `excursion_empty_of_p_one` | l.467 | F | Literal. |
| 46 | `lintegral_Ktime` | l.468 | F | E[K] = ∞. `Ktime` uses the raw count, which equals the count of the reduced Y word. |
| 47 | `expEfinite` | l.expEfinite, l.486 | F | χ < 2 implies E\|E\| < ∞, and each of C, H, c, h has expected count E\|E\|/4. |
| 48 | `monotonicity` | l.monotonicity, l.608 | F | The `Valid` hypotheses are the section's standing assumptions (l.594). `le` matches l.598. Random tests (20k pairs): 0 failures. |
| 49 | `dis_change_le_two` | proof of l.condexpbound, l.624 | F | The deterministic claim from the proof. In random tests the max observed change was 2 and there were no violations. |
| 50 | `condexpbound` | l.condexpbound, l.615 | F | The martingale is in k for the fixed stack S₀, with increments ≤ 2 a.s. and value 𝒟_N at k = N. The filtration σ(X(j): 1 ≤ j ≤ k) is correct. |
| 51 | `condexpbound_C` | l.condexpbound, l.617 | F | σ(𝒞_j, j ≤ N) = σ(burger indicators of X(1..N)), since 𝒞_0 is fixed. Correct. |
| 52 | `martingalebound` | l.martingalebound, l.654 | F | Literal: ≥ a, j ∈ {1..n}, bound e^{−a+1/2}. |
| 53 | `translateprob` | l.translateprob, l.664 | FD | Constants are uniform over S₀ ("for any choice of S₀"), j ∈ {0..n}, strict >. Replacing \|𝒟_j\| by \|𝒟_j − 𝒟_0\| is exactly the paper's WLOG at l.668. The note is accurate. |
| 54 | `wordlength_det_stack` | proof of l.wordlength, l.690 | FD | The constant correction 2M → ⌈2M+2⌉ is a slight weakening of the paper's intermediate claim. It is not shown to be strictly necessary (see S-2), but it is legitimate. Brute-force check: no failures. |
| 55 | `wordlength_det` | proof of l.wordlength, l.690 | FD | The correction is needed. With M = 1 the word CcCcCcCccChHC keeps \|𝒟_k\|,\|𝒞_k\| ≤ 1 from the alternating H-topped stack, yet \|X(1,13)\| = 5 = 5M. That violates the paper's strict "< a√n = 5M". 5M+6 is a safe repair. |
| 56 | `wordlength` | l.wordlength, l.685 | FD | The typo e^{−C₂n} → e^{−C₂a} is correct. For fixed small a the probability tends to a positive constant (Brownian scaling), so the printed form is false. The corrected form is what the proof gives. |
| 57 | `chinot2zerovariance` | l.chinot2zerovariance, l.697 | F | Literal. |
| 58 | `zerovariancemeansmaximumdnsmall` | l.zerovariancemeansmaximumdnsmall, l.704 | FD | The stray ⌋ is read as 1 ≤ j < nt. For integer j, `Ico 1 ⌈nt⌉₊` is exactly {1 ≤ j < nt}. Convergence in probability is `TendstoInMeasure`. |
| 59 | `distightness` | l.distightness, l.713 | F | Literal. |
| 60 | `half_le_of_expE_finite` | proof of T1, l.750 | F | "E\|E\| < ∞ implies p ≥ 1/2". |
| 61 | `reduce_eq_empty_iff_dyck` | l.810-812 | F | For F-free words, W̄ = ∅ iff both projections are Dyck words. Mapping H/C to U and h/c to D is right. |
| 62 | `reduce_eq_empty_iff_quadrant` | l.810-812 | F | The same condition as a quadrant excursion from 0 to 0. |

**Totals:** F = 51, FD = 11, S = 0, W = 0.

## Suspect or wrong items

No statement is wrong or suspect in a way that changes its mathematical content. Below are the minor points I
checked hardest, with optional fixes.

**S-1. `Dwalk_eq_disSeg`: the hypothesis `hY` is redundant, and its justification is slightly off.**
The note says the hypothesis is needed because `\dis` is only defined on F-free words. In the Lean model, an
unresolved F (Y n = F) occurs only at a globally unmatched flexible order, whose junk `disc` is 0. Such an F
cannot consume a burger inside any window: by U2(a), consuming within the window would be a match. So it
contributes 0 to both the increment sum and the reduced-word discrepancy, and every cancelled pair (Cc, Hh) has
net discrepancy 0. The identity therefore holds without `hY`. Keeping `hY` only weakens the statement on a
μ-null event, so it is acceptable.
Recommended fix (optional): drop `hY`, or reword the note to say the hypothesis is kept for conceptual alignment
and is not needed.

**S-2. `wordlength_det_stack`: is "correction" the right word?**
I brute-forced every symbol sequence that keeps \|𝒟_k\|,\|𝒞_k\| ≤ M, starting from the alternating stack.
- **M = 1 (lengths ≤ 14):** the deepest original burger consumed is the one at depth 1. Its edge spans heights
  −2 to −1, so it is not "strictly below height −2M = −2". This is consistent with the paper's intermediate
  claim, read with edges.
- **M = 2 and M = 3 (shorter lengths):** the deepest consumed depth is 3 and 5, i.e. 2M−1 in every run.

So the paper's depth claim may be true as stated, depending on how "below height" is read for an edge. The
paper's final inequality (\|X(1,i)\| < 5M) is definitely false at the boundary (#55). Either way the Lean
version (depth ⌈2M+2⌉) is implied by any correct reading, and it suffices for L12.
Recommended fix: reword the note to say "we use a safe O(1)-enlarged depth; the paper's printed constants fail
at the boundary for the final length bound." Avoid asserting outright that the depth claim is false.

**S-3. `foster_lyapunov`: cosmetic points.**
- **`𝒵 0`:** the hypotheses quantify n ≥ 1, but `hadapt` also requires `𝒵 0` to be measurable for the trivial
  σ-algebra, so it must be a.s. constant. The paper's process starts at n = 1, and `𝒵 0` is never used
  elsewhere. This is harmless (any constant can be supplied) but slightly unnatural.
- **`pk = ∞`:** allowing `pk = ∞` in h2 is harmless.
- **The h3 "∞ ≤ ∞" loophole:** it is closed, because h3 must hold for every F_n-measurable A, including truncations.

Recommended fix (optional): index 𝒵 from 1 explicitly, or say in the note that `𝒵 0` is a dummy.

**S-4. `brownianlimit`: points I checked closely.**
1. **Scaling.** α = max(1−2p,0) = `alpha p`. The coordinates are (𝒟, 𝒞), matching A_n = (𝒟_n, 𝒞_n) (l.325). The
   limit's first coordinate is B¹ at time αt, which agrees with Var 𝒟_n ≈ (1−2p)n in L1. 𝒞 is a simple random
   walk with unit variance, matching B²_t.
2. **The limit integral is not a junk value.** `IsBrownianReal` (Mathlib) extends the pre-Brownian property
   with `∀ᵐ ω, Continuous`. So `bmLimitPath` is a.s. the genuine continuous path: B_i(0) = 0 a.s. glues the two
   halves at t = 0. It is a.e.-measurable into the separable space C([−T,T],ℝ²), so the Bochner integral on the
   right side is the actual expectation, not a junk 0.
3. **The left side is not vacuous.** The extra conjunct asserts a.e.-strong measurability, so the left integrals
   cannot be junk 0 either.
4. **Two-sided limit.** Using four independent BMs for t ≥ 0 and t ≤ 0 is the natural two-sided reading.
   Stationarity of increments makes it true. The deviation is documented, and it implies the one-sided version.

Verdict: FD (clean).

## Definitions review

**`Sym`, `symLaw`, `mu`.**
- Weights are C 1/4, H 1/4, c (1−p)/4, h (1−p)/4, F p/2, with `order .C` = c and `order .H` = h (l.243). The
  symbol identification is correct, and the total mass is 1 (the instance proves it).
- `mu = Measure.infinitePi` over ℤ gives the i.i.d. product on Ω = Θ^ℤ.
- `p : unitInterval`, so p ∈ [0,1] as in the paper. There is no empty-range loophole.

**`cnt`, `disc`, `cntW`, `discW`.**
- cnt is +1 on burgers and −1 on all orders including F (l.321) ✓.
- disc is +1 on {H, c} and −1 on {C, h} (l.321: #{H,c} − #{C,h}) ✓. The signs agree with Figure `stackchange`:
  H is an up-right edge (dx = +1), and consuming an H via h moves the tip by −1 = disc(h) ✓.
- disc F = 0 is junk. It is only reachable on a null event, or not at all after resolution (see S-1).

**`Reduced`, `reduce`, `reduceRight`.**
- `fill` excises the rightmost fillable burger (`extractLast`), otherwise appends the order on the right (l.193) ✓.
- `stepLeft` cancels the leftmost fillable order (`extractFirst`) ✓.
- Both reproduce the paper's two tables: X(1,9) = cch|CH, X(−8,0) = |CHH.

**`IsMatch`, `phi`, `Matched`.**
- `IsMatch` is the paper's equivalent characterization: X m = b, and n is the least index > m at which X(m,n)
  has no b-burger. U2(a) ties it to the primary definition.
- `phi` uses `Classical.choose`, which is unambiguous thanks to U2(c)/(c').
- `none` encodes ±∞, with the sign implied by the type of X(m).
- No vacuity: `allmatched` asserts `some`.

**`Y`.** F becomes `order b`, where b is the type of the burger at φ(n), so F → c if C was consumed and F → h if
H was consumed (l.317) ✓. The junk value (stays F) is only reachable when φ(n) = none, a null event by P2. The
inner `| _ => .flex` branch is unreachable.

**`walk`, `Cwalk`, `Dwalk`, `Aint`, `Apath`, `linInterp`, `interpSum`, `rescaledPath`.**
- `walk` is the two-sided partial sum normalised at 0 ✓.
- Linear interpolation is standard.
- `rescaledPath` at ε = 0 is the junk constant 0, which is irrelevant because the limit is over ε → 0⁺.

**`window`, `segment`.** `window X a b` = ∅ for b < a, which gives the paper's convention Y(1,0) = ∅ ✓.

**`disSeg`, `couSeg`.** These are discrepancy and count of the reduced Y-window, matching the paper's
𝒟(a,b) = 𝒟(Y(a,b)) ✓.

**`Jtime`, `Ktime`, `excursion`.**
- J is the least j ≥ 1 with burgers in X(−j,−1) (l.365) ✓.
- K is the least k ≥ 0 with cou(1,k+1) < 0, computed on the raw segment. That equals the paper's quantity
  because reduction preserves the count ✓.
- The junk value 0 is used only on null events. Statements that need finiteness either assume it (`diswordlength`,
  `excursion_no_flex`) or are a.s./integral statements.
- E = X(1,K), with E = ∅ when K = 0 ✓.

**`chiE`, `chi`, `varD`, `tailD`, `tailC`.**
- These match l.365, l.386 and l.390.
- `chi` is `toReal` of a lintegral. Its finiteness is part of V2, so the ∞ ↦ 0 junk value cannot silently make
  χ = 0 in the statements that use it.
- The integrands of `tailD`/`tailC` are bounded by n, so the Bochner integrals are genuine.
- `varD` is `ProbabilityTheory.variance` of a bounded variable, so it is genuine.

**`EStack`.**
- `stack 0` is the top. `push` moves the tip by (dx, +1). `consume` removes the highest burger matching the
  order, found with `Nat.find` (smallest index = highest), and moves the tip by (−dx, −1). F consumes the top.
  All of this matches Figure `stackchange` and the 𝒟/𝒞 increments.
- `Valid` requires infinitely many burgers of each type plus an even tip sum (l.594). It is not vacuous, as the
  `alternating` stack shows.
- `consume`'s junk value (unchanged stack) is unreachable for valid stacks.
- `pathX k` is the horizontal coordinate at depth k. `le` means the same tip height and pathwise ≤ at integer
  heights. That is equivalent to the paper's "every horizontal line" condition, because the paths are
  piecewise linear with slopes ±1.
- `Dfrom`/`Cfrom` give the tip after driving with X(1..j) ✓.

**Filtrations.**
- `posFiltration k` = σ(X(j): 1 ≤ j ≤ k) ✓.
- `cPathSigma N` = σ(isBurger X(1..N)), which is σ(𝒞_j : j ≤ N) for fixed 𝒞_0 ✓.
- `ltFiltration n` = σ(Z_i : i < n), the paper's σ(Z_1..Z_n) after the 0-based shift ✓.

**`alpha`.** max(1−2p, 0) ✓.

**`bmLimitPath`.** It is continuous a.s., since `IsBrownianReal` includes path continuity. See S-4.

**`maxAbsD`.** It is a max over 1 ≤ j < ⌈nt⌉, which for integer j is exactly 1 ≤ j < nt. The empty range gives 0 ✓.

## Executable checks (Python, scratchpad)

- **`reduce`, `reduceRight`, finite matching, `IsMatch`, four-case characterisation.** 4000 random words of
  length ≤ 12 over all five symbols, checking: reduceRight = reduce; reduce is idempotent on reduced words;
  U1(b) and U1(c); P3 in finite form; IsMatch ⟺ FinMatch ⟺ four cases on all pairs. Result: 0 failures.
- **Embedded stacks.** 20,000 random pairs S ≤ S′ with finite random prefixes and alternating tails, driven by
  random words. Monotonicity: 0 failures. Single-symbol change in 𝒟_N: max 2, 0 failures.
- **L12a.** Exhaustive DFS over all sequences keeping \|𝒟_k\|,\|𝒞_k\| ≤ M from the H-topped alternating stack.
  - M = 1, lengths ≤ 14: the deepest consumed original burger is at depth 1. The maximum \|X(1,i)\| is 5 = 5M,
    attained by CcCcCcCccChHC, so the paper's strict "< 5M" fails. `wordlength_det_stack` (part (a)) had 0
    failures.
  - M = 2, lengths ≤ 11: the deepest consumed original burger is at depth 3 (edge at heights −4..−3). The
    maximum \|X(1,i)\| is 10 = 5M, attained by ccCChhHCHC, so the strict bound fails again.
  - M = 3, lengths ≤ 10: depth 5; maximum length 10, below 5M only because the length cap binds.
  - Across all runs: part (a) had 0 failures and part (b) (≤ 5M+6) had 0 failures. The observed deepest
    consumed depth is 2M−1, which is consistent with the paper's depth claim read edge-wise (see S-2).
