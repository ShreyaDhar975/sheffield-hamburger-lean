# Plans for the hardest remaining statements

Statements covered: L16 `distightness`, L2 `chigives`, L1 `pchivariance`, L13 `chinot2zerovariance`, L15 `half_le_of_expE_finite`, P4 `bottleneck_finite`, T1 `brownianlimit`, R1 `generalization`, U14 `logprobtozero`, U15 `infinite_volume_limit`.

Line numbers refer to `source/hamburger.tex`. A Lean name with no file is either in `Statements*.lean`/`Defs.lean` or a proved theorem in `SheffieldHamburger/Proofs/` (file given at first use). Every Mathlib name cited was checked by grep against the local Mathlib (`.lake/packages/mathlib`, HEAD 2026-11-16).

Difficulty tags: **E** (easy, under 150 lines), **M** (medium, 150-600 lines), **H** (hard, 600-2000 lines), **H+** (over 2000 lines). Each lemma lists (a) what already exists, (b) what must be built, and (c) the difficulty.

---

## Main findings

1. **L16 can be proved with elementary tools, and its hypothesis `χ ≠ 2` is not needed.** The repaired proof shows that `Var 𝒟_n = o(n)` alone implies `E[|𝒟(-n,-1)| 1_{J>n}] → 0`. It needs only two ingredients. The first is polynomial martingales of the killed simple random walk (`Z`, `Z²`, `Z³`). The second is a counting argument over windows, which turns the already-proved L14 into an `o(n^{-1/2})` estimate. It needs no Bessel-3 process, no h-transform measure `μ_∞`, and no Radon-Nikodym comparison.
2. **L13's sketch has a gap, but it can be repaired.** The paper uses the claim "the stacks at times 0 and n agree below the top `a√n`". That claim does **not** follow from `l.wordlength` alone. It needs an extra deterministic lemma, "the uneaten burgers above the deepest eaten one all have one type", combined with the balance in L7. The repaired L13 really proves **L13′: `E|E| < ∞ ⇒ Var 𝒟_n = o(n)`**. This gives L15 at once: L13′, then L16′, then the proved `chivalue`.
3. **T1 needs no Donsker, no martingale CLT and no Kolmogorov-Chentsov.**
   - Tightness follows from the proved L12 (`wordlength`, exponential tails of `sup_{i≤n}|X(1,i)|`), a union bound, and Mathlib's Arzelà-Ascoli and Prokhorov.
   - The finite-dimensional limits follow from an *exact* block-independence structure plus a hand-made Taylor argument on characteristic functions. The block structure uses local versions of the increments, which differ from the true increments only by `#F` in the reduced block word.
   - The key new estimate is `E #F(X(1,n)) = o(√n)` when `χ = 2`, which holds for `p ≤ 1/2`. It follows from `√j·P(J>j) → 0`, which uses the same elementary walk estimates as L16. This **bypasses** the paper's route through "`E|E| = ∞` and L7, part 2".
4. **The paper's "infinitely divisible ⇒ Gaussian" step (l.754) is false as stated.** A centred Poisson variable is a counterexample. The step needs the third-moment (Lyapunov) bound supplied by L12. The plan below avoids this step entirely.
5. **U14 and U15 have elementary proofs.**
   - U14 needs only L12 and a "complete the word" construction. It gives `μ{X(1,N)=∅} ≥ exp(-C√N)` and does not use T1.
   - U15 needs U14 plus Hoeffding's inequality, which is in Mathlib as `measure_sum_ge_le_of_iIndepFun`, applied to residue classes. It does not use Cramér or Sanov.
6. **R1 at `p = 1/2` with an arbitrary `S₀`.** The paper's justification (through `E|E| = ∞`) only covers `p < 1/2`. Finding 3 covers `p = 1/2`, so R1 is true as stated in Lean.
7. **P4 is the most expensive item, but it needs no Markov-chain ergodic theory.** Its plan is: a "lagging-advance" chain, Foster-Lyapunov twice (`foster_lyapunov`), Wald's identity, and a path-law transfer from an auxiliary i.i.d. model.

---

## 0. Shared notation and shared new lemmas

### Notation

- `ξ_i := (X i).cnt ∈ {±1}`. We have `(Y X i).cnt = ξ_i` (`cnt_Y`, Variance.lean).
- `𝒞_n = Cwalk X n`, `𝒟_n = Dwalk X n`, and `A_n = (𝒟_n, 𝒞_n)`.
- `dx(H) = +1` and `dx(C) = -1` (`Burger.dx`).
- `X(a,b) = window X a b`, with `ord(a,b)` its order list, `bur(a,b)` its burger list (top = last), and `|X(a,b)|` its length.
- Backward walk: `S_j := Sw j X = Σ_{k<j} xi k X = 𝒞`-count of `X(-j..-1)`. We write `Z_j := 1 - S_j` and `𝔄_n := {S_j ≤ 0 for all j ≤ n} = {Z_j ≥ 1 for all j ≤ n}`. `𝔄_n` is `DepPast n` (Variance.lean).
- `T_n(ℓ) := Σ_{i<ℓ} dx(pastStackSeq X n i)`: the net hamburger excess among the top `ℓ` burgers of `X(-∞,n)`.
- `N(a; ℓ) := #{0 ≤ j < ℓ : bur(a, a+j-1) = []}`, writing `bur(a,a-1) := []`. Set `N_n := N(1; n)`.

### S1. Killed-walk moments (new; **M**)

For every `n ≥ 0`:
- (a) `E[Z_n 1_{𝔄_n}] = 1`;
- (b) `E[Z_n² 1_{𝔄_n}] = 1 + Σ_{j<n} μ(𝔄_j)`;
- (c) `E[Z_n³ 1_{𝔄_n}] = 1 + 3n`;
- (d) `μ(𝔄_n) ≤ 2/√n` for `n ≥ 1`;
- (e) `E[Z_n 1_{𝔄_n} 1{Z_n > x}] ≤ (1+3n)/x²` for `x > 0`.

*Proof.*
1. `Z_{n+1} = Z_n - ξ_{-(n+1)}`. On `𝔄_n` we have `Z_n ≥ 1`, so `𝔄_{n+1} = 𝔄_n ∩ {Z_{n+1} ≠ 0}`. Therefore `E[g(Z_{n+1})1_{𝔄_{n+1}}] = E[g(Z_{n+1})1_{𝔄_n}]` whenever `g(0) = 0`.
2. Expand `(z-ξ)^k` with `ξ² = 1`. The terms linear in `ξ` vanish by `integral_mul_xi`, since `1_{𝔄_n} Z_n^m` is `DepPast n`. This gives:
   - `E[Z_{n+1}1] = E[Z_n1]`;
   - `E[Z_{n+1}²1] = E[(Z_n²+1)1]`;
   - `E[Z_{n+1}³1] = E[(Z_n³+3Z_n)1]`.
3. Induction on `n` gives (a), (b) and (c).
4. For (d): by Cauchy-Schwarz with `Z² = Z^{1/2}Z^{3/2}`, `E[Z²1] ≤ √(E[Z1]E[Z³1]) = √(3n+1)`. The events `𝔄_j` are decreasing, so `n·μ(𝔄_n) ≤ Σ_{j<n}μ(𝔄_j) ≤ √(3n+1) ≤ 2√n`.
5. (e) is Markov's inequality applied to `Z³`.

(a) Exists: `integral_mul_xi`, `Sw`, `xi`, `DepPast` (Variance.lean). The template for these stopped-walk identities is `integral_sq_stopSum` (Variance.lean) and `meas_apos` (AllMatched.lean). (b) Build: the three recursions and Cauchy-Schwarz (`integral_mul_le_Lp_mul_Lq`, or the `L²` inner product). (c) **M**.

### S2. Local bound for the simple random walk (new; **E**)

For `ℓ ≥ 1` and all `k`, `P(Σ_{i<ℓ} ξ_i = k) ≤ 1/√ℓ`.

*Proof.* Put `a_k := binom(2k,k)/4^k`. From `a_{k+1} = a_k(2k+1)/(2k+2)` and `(2k+1)(2k+3) ≤ (2k+2)²`, induction gives `a_k² ≤ 1/(2k+1)`. The maximal probability is `a_k` for `ℓ = 2k`, and `a_k(2k+1)/(2k+2) ≤ a_k` for `ℓ = 2k+1`.

(a) Exists: the law of `ξ` (`integral_cnt` in Variance.lean, used inside `integral_mul_xi`); Mathlib `Nat.choose`, `Nat.centralBinom`. (b) Build: the binomial pmf of a sum of i.i.d. `±1` variables under `mu p`, or just the bound via the recursion `P(S_{ℓ+1}=k) = (P(S_ℓ=k-1)+P(S_ℓ=k+1))/2` together with the maximum at the centre. (c) **E-M**.

### S3. Stationarity and symmetry toolkit (mostly exists; **E**)

`shiftBy s` preserves `μ` (`mp_shiftBy`, VarianceChain.lean and InfStacks.lean). It commutes with `window`, `IsMatch` and `Y` (`window_shiftBy`, `isMatch_shiftBy`, `Y_shiftBy`), and `Dwalk (shiftBy s X) i = Dwalk X (i+s) - Dwalk X s` (`dsum_shiftBy`, `Dwalk_eq_dsum`). The swap `swapSeq` preserves `μ` (`measurePreserving_swapSeq`) and flips `𝒟` (`Dwalk_swap`, `disSeg_swap`). Events depending on disjoint finite coordinate sets are independent (`indep_inter`, InfStacks.lean, built on Mathlib `iIndepFun_infinitePi` and `iIndepFun.indepFun_finset`).

New:
- (i) `pastStack (shiftBy s X) n = (pastStack X (n+s)) - s`, so `T_n(ℓ)(X) = T_0(ℓ)(shiftBy n X)`. This follows from `isMatch_shiftBy` (**E**).
- (ii) A *k-fold* version of `indep_inter`: `iIndepFun` of `k` functions of pairwise disjoint finite coordinate blocks. Do induction with `iIndepFun.indepFun_finset`, or group the coordinates directly from `iIndepFun_infinitePi` (**E-M**).

### S4. Increments are controlled by the reduced word (mostly exists; **E**)

For `a ≤ b`:
- `|𝒟_b - 𝒟_{a-1}| = |disSeg X a b| ≤ |X(a,b)|` (`abs_disSeg_le`, `disSeg_eq_dsum`; a.s., since a.s. `Y` has no `F`);
- `|𝒞_b - 𝒞_{a-1}| = |cntW X(a,b)| ≤ |X(a,b)|` (`couSeg_eq_cntW`, `cntW_segment_Y`).

**Moment corollary (new, M).** From `wordlength` (Tails.lean), for each `q ≥ 1` there is `C_q` with `E[(max_{i≤n}|X(1,i)|/√n)^q] ≤ C_q` for all `n ≥ 1`. The proof is the layer-cake formula (Mathlib `lintegral_rpow_eq_lintegral_meas_lt_mul`, or a direct `∫ q a^{q-1} C₁e^{-C₂a} da`).

### S5. Each unfilled `F` needs an empty burger stack (new; **E**)

For `a ≤ b`: `#F(ord(a,b)) ≤ N(a; b-a+1)`.

*Proof.* Suppose the `F` at position `i` lies in `ord(a,b)`. By `window_toWord_eq_unmatched` it is unmatched inside `[a,b]`, hence unmatched inside `[a,i]`. So when `X(a..i)` is folded, the `F` found no burger, i.e. `bur(a,i-1) = []`. The map `i ↦ i - a` is injective. (a) Exists: `window_toWord_eq_unmatched`, `orders_prefix_reduce_append`, `Reduced.step`. (c) **E**.

### S6. `E N_n = 1 + Σ_{1≤j<n} μ(J > j)` (new; **E**)

`{bur(1,j) = []}` is mapped by `shiftBy (-(j+1))` onto `{bur(-j,-1) = []}`. That event equals `{J > j}`: use `Jtime_eq_iff` and burger-stack monotonicity `burgers_suffix_reduce_append`.

### S7. Key estimate: `χ = 2 ⇒ √j·μ(J>j) → 0`, hence `E N_n = o(√n)` and `E #F(ord(a,a+ℓ-1)) = o(√ℓ)` uniformly in `a` (new; **M**)

*Proof.* Fix `δ > 0` and write `μ(J>j) ≤ μ(𝔄_j ∩ {Z_j ≤ δ√j}) + μ(J>j, Z_j > δ√j)`.

- **First term.** Put `m = ⌊j/2⌋`. Conditioning on `σ(ξ_{-1..-m})` (independence as in S3), the probability of `{Z_j = y}` given that past is `P(S_{j-m} = Z_m - y) ≤ 1/√(j-m)` by S2. Hence `μ(𝔄_j, Z_j = y) ≤ μ(𝔄_m)/√(j-m) ≤ 6/j` by S1(d). Summing over `y ≤ δ√j` gives at most `6δ/√j`.
- **Second term.** On `{J>j}`, `Z_j = 1 - S_j` and `-S_j = |X(-j,-1)| ≥ 0`. So the term is `≤ E[(-S_j) 1_{J>j}]/(δ√j - 1) = -tailC(j)/(δ√j-1)`. Since `χ = 2`, `tailC → 0` (`chi_eq_two_iff`, Variance.lean).

Therefore `limsup √j μ(J>j) ≤ 6δ` for every `δ`. Cesàro summation then gives `Σ_{j<n} o(j^{-1/2}) = o(√n)`. Uniformity in `a` follows from stationarity, and S5 gives the bound on `#F`.

(a) Exists: `chi_eq_two_iff`, `tailC`, S1, S2, `indep_inter`. (b) Build: the conditioning step, as an `indep_inter`-style product formula summed over the value of `Z_m`. (c) **M**.

---

## 1. L16 `distightness` (repaired)

**Target (Statements.lean L536).** If `χ ≠ 2` and `Var 𝒟_n = o(n)`, then `tailD p n → 0`.

We prove the stronger **L16′**: `Var 𝒟_n = o(n) ⇒ tailD p n → 0`. The hypothesis `χ ≠ 2` is never used.

Fix `η > 0`. Define:
- `q_n := μ(J > n, |disSeg X (-n) (-1)| > η√n)`;
- `G_k := {bur(k-n, k-1) = []}`;
- `E_k := G_k ∩ {|disSeg X (k-n) (k-1)| > η√n}`.

**L16.1 (inclusions; E).** `{J > n} ⊆ 𝔄_n`, and on `{J>n}` we have `|disSeg X (-n) (-1)| ≤ -S_n ≤ Z_n`.
- (a) `abs_disSeg_le_neg_couSeg` (Variance.lean), `couSeg_eq_cntW`, and `Jtime` monotonicity (`burgers_suffix_reduce_append`).

**L16.2 (stationarity; E).** `μ(E_k) = q_n` for every `k ∈ ℤ`.
- (a) `mp_shiftBy`, `window_shiftBy`, `Y_shiftBy`. (b) A one-line transport of `disSeg` under the shift.

**L16.3 (windows that are empty of burgers are record times; E).** For `1 ≤ k ≤ n`, `G_k ⊆ Rec_{k-1} := {𝒞_{k-1} ≤ 𝒞_i for all 0 ≤ i ≤ k-1}`.
- *Proof.* On `G_k`, every `bur(k-j,k-1)`, `1 ≤ j ≤ n`, is empty (suffix monotonicity). So `𝒞_{k-1} - 𝒞_{k-1-j} = cntW ≤ 0`, and `k-1-j` ranges over `[0,k-2]`.

**L16.4 (second moment of the number of record times; M).** Let `R_n := Σ_{m=0}^{n-1} 1_{Rec_m}`. Then `E[R_n²] ≤ 60 n`.
- *Proof.* `Rec_m = (shiftBy (m+1))^{-1}(𝔄_m)`, so `μ(Rec_m) = μ(𝔄_m) ≤ 2/√m` (S1(d)).
- For `m < m'`, `Rec_m ∩ Rec_{m'} ⊆ Rec_m ∩ Rec'_{m,m'}`, where `Rec'_{m,m'} = {Σ_{l=m'-i+1}^{m'} ξ_l ≤ 0 for i ≤ m'-m}` depends only on `ξ_{m+1..m'}`. It is independent of `Rec_m` (`indep_inter`) and has probability `μ(𝔄_{m'-m})`.
- Hence `E R_n² ≤ Σ_m μ(𝔄_m) + 2(Σ_{m<n} μ(𝔄_m))² ≤ (1+4√n) + 2(1+4√n)² ≤ 60n`.

**L16.5 (the bad event; E-M).** `E_k ⊆ Bad_n := {max_{-n-1≤j≤n-1}|𝒟_j| > η√n/2}` for `1 ≤ k ≤ n`, and `μ(Bad_n) → 0`.
- *Proof.* We have `disSeg X (k-n)(k-1) = 𝒟_{k-1} - 𝒟_{k-n-1}`. With `X' = shiftBy (-n-1) X`, `max_{-n-1≤j≤n-1}|𝒟_j(X)| ≤ 2 max_{i≤2n}|𝒟_i(X')|`. So `μ(Bad_n) ≤ μ(maxAbsD X n 3 > η√n/4) → 0` by **L14** `Sheffield.Proved.zerovariancemeansmaximumdnsmall` (L14.lean) with `t = 3`.
- (a) L14, `dsum_shiftBy`, `mp_shiftBy`.

**L16.6 (an `o(n^{-1/2})` bound; E).** `n·q_n = E Σ_{k=1}^n 1_{E_k} ≤ E[R_n 1_{Bad_n}] ≤ √(60n)·√μ(Bad_n)`. Hence `√n·q_n → 0`.

**L16.7 (assembly; E-M).** For every `M > 0`:
`tailD(n) ≤ η√n·μ(J>n) + M√n·q_n + E[Z_n1_{𝔄_n}1{Z_n > M√n}] ≤ 2η + M√n q_n + 4/M²`.
- This uses L16.1, S1(d) and S1(e). Therefore `limsup tailD ≤ 2η + 4/M²`, and letting `η → 0`, `M → ∞` gives the limit. `tailD ≥ 0` is trivial.

**Status.** All inputs exist except S1, S2 and the small transports. **Estimate: H− (about 700-1000 lines), high confidence.**

**Where the paper's sketch (l.716-743) goes wrong.**
- It is not wrong in substance, but it is incomplete.
- Its tightness of `n^{-1/2}|𝒞|` under `μ_n` (e.muncoudelta) is replaced here by S1(e).
- Its RN comparison between the "recentred at the minimum" law and `μ_∞` is replaced by the exact window counting in L16.3-L16.6, which is a "many windows, few records" argument.
- The remark that `μ_∞{J=∞} > 0` (l.722) is irrelevant to the conclusion.

---

## 2. L13 (repaired as L13′), L2, L1, L15

### Prerequisite (in progress in Fractions.lean): L6 (4) and L7 (first conjunct)

- **L7a.** If `E|E| < ∞`, then a.s. `T_0(ℓ)/ℓ → 0`. This is `stackfraction`, first conjunct, with `T_0(ℓ) = 2·#H(top ℓ) - ℓ`.
- *Proof sketch.*
  - L6 (4) and `O_blocks_iid` (Blocks.lean) show that the blocks `β_m = X(-O_m,-O_{m-1}-1)` are i.i.d. all-burger words with `E|β| < ∞`, and that `X(-∞,0)` read from the top is `β_1 β_2 …` (with `pastStack_limit` and `window_burgers_eq_pastStack`, InfStacks.lean).
  - `h_m := #H(β_m) - #C(β_m)` has mean 0 by the swap (`Jtime_swap`-style invariance of `Otime`).
  - Apply `strong_law_ae` (Mathlib) to `h` and to `|β|`. Note `E|β| > 0`, because `P(|β_1| = 1) ≥ P(X(0) burger) = 1/2`.
  - Interpolate between block ends using `|β_{m+1}|/m → 0` a.s.
- Difficulty **M** once L6 (4) is done.

### L13′. If `E|E| < ∞` then `Var 𝒟_n = o(n)`.

**L13.1 (comparing the two stacks; deterministic; M).** Assume `allmatched` holds at `X` and let `n ≥ 1`.
- Let `i_b := min{i ≤ 0 : X(i) burger, φ(i) ∈ [1,n]}`. If no such `i` exists, put `d := 0`.
- Otherwise let `d := |bur(i_b, 0)|` (the depth of the deepest burger of `X(-∞,0)` eaten during `[1,n]`). Let `j' := #{i ≤ 0 : φ(i) ∈ [1,n]}`, `j := |ord(1,n)|` and `k := |bur(1,n)|`.
- Then for any `m ≤ i_b`:
  - (i) `bur(m,0) = P ++ R₀` and `bur(m,n) = P ++ R₁`, with `|R₀| = d` and `R₁ = R_surv ++ bur(1,n)`, where `R_surv` is the sublist of `R₀` of uneaten burgers;
  - (ii) all entries of `R_surv` have the type `≠ X(i_b)`, and `R_surv = []` if `X(φ(i_b)) = F`;
  - (iii) `j' ≤ j` and `|R_surv| = d - j'`;
  - (iv) `𝒟_n = Σ_{b∈R₁} dx b - Σ_{b∈R₀} dx b = T_n(|R₁|) - T_0(d)`;
  - (v) `d ≤ 2j + |T_0(d)|`.
- *Proof.*
  - (i): use the P3 description (`window_toWord_eq_unmatched`; `window_burgers_eq_pastStack`, InfStacks.lean). Positions `< i_b` with `φ > 0` have `φ > n`, so they form the common bottom `P`.
  - (ii): apply `isMatch_iff_cases` (Reduction.lean) to the match `(i_b, φ(i_b))`. The middle word `X(i_b+1, φ(i_b)-1)` contains only symbols of the opposite type (or only orders `c`/`h` in the `F` case). A survivor `i ∈ (i_b,0]` has `φ(i) > n ≥ φ(i_b)`, so it appears as a burger of that reduced middle word.
  - (iv): `ord(m,n) = ord(m,0)` with the same `Y`-values, and the `disc` of an `F`-free reduced `Y`-word is additive. Use `disSeg_eq_dsum` (VarianceChain.lean) and `sumW_toWord` (Variance.lean). Then telescope over `P`. The top `ℓ` of `bur(m,n)` are the top `ℓ` of `X(-∞,n)` by `window_burgers_eq_pastStack`.
  - (v): `T_0(d) = ±|R_surv| + (sum over the j' eaten burgers)`, so `|T_0(d)| ≥ (d - j') - j'`.
- (b) Build: the bookkeeping from positions to depths. (c) **M** (about 400 lines).

**L13.2 (stationarity of `T`; E).** `T_n(ℓ)(X) = T_0(ℓ)(shiftBy n X)`, from S3(i).

**L13.3 (`𝒟_n/√n → 0` in probability; M).**
- Fix `a`, `η ≤ 1/3` and `L`. Let `Bal_L := {|T_0(ℓ)| ≤ ηℓ for all ℓ ≥ L}`. By L7a, `μ(Bal_Lᶜ) → 0` as `L → ∞`.
- On `{|X(1,n)| ≤ a√n} ∩ Bal_L(X) ∩ Bal_L(shiftBy n X)`, L13.1(v) gives `d ≤ max(L, 3a√n)` and `|R₁| ≤ d + k ≤ L + 4a√n`. Hence `|𝒟_n| ≤ 3L + 7aη√n`.
- The complement has probability `≤ C₁e^{-C₂a} + 2μ(Bal_Lᶜ)` (by `wordlength` and `mp_shiftBy`).

**L13.4 (from probability to variance; E-M).** We have `E 𝒟_n = 0` (`integral_Dwalk`, InfStacks.lean) and `|𝒟_n| ≤ |X(1,n)|` (S4). Then `E[𝒟_n²/n] ≤ η² + √(E[𝒟_n⁴/n²])·√μ(|𝒟_n|>η√n)`, and the fourth moment is bounded by S4. Alternatively use Mathlib `tendstoInMeasure_iff_tendsto_Lp_finite` with uniform integrability.

**L13 (`chinot2zerovariance`; E).** `χ ≠ 2` and `chi_mem_Icc` give `χ < 2`. Then `expEfinite` (Blocks.lean) gives `E|E| < ∞`, and L13′ applies.

**Estimate for L13′: H− (about 900 lines on top of L7a). Confidence is high once L6 (4) and L7a land.**

**Where the paper's sketch (l.701) goes wrong.** The step "by l.wordlength, the stacks agree except for the top `a√n` burgers" is unjustified. `|X(1,n)|` small does not bound the depth `d` of the deepest burger eaten. L13.1(ii) and (v), combined with L7a, close the gap. The tail bound used at the end should be `|𝒟_n| ≤ |X(1,n)|` plus L12, not `translateprob`. `translateprob` concerns a fixed `S₀`, while here the stack is the random stationary one.

### L16 verbatim (E)

`distightness p h hvar := L16′ p hvar`.

### L2 `chigives` (E)

`⟨chinot2zerovariance p h, L16′ p (chinot2zerovariance p h)⟩`.

### L1 `pchivariance` (E-M, about 120 lines)

Case analysis using `p12`, `chivalue` and `chigives` (VarianceChain.lean):
- If `χ = 2`: `p12` gives `p ≤ 1/2` and `Var = (1-2p)n + o(n)`.
- If `χ ≠ 2`: L2 and `chivalue` give `χ = 1/p` and `p ≥ 1/2`.

So:
- `p < 1/2` forces `χ = 2`.
- `p > 1/2` forces `χ ≠ 2`.
- At `p = 1/2`, `χ ≠ 2` would give `χ = 1/p = 2`, a contradiction. So `χ = 2 = 1/p`, `Var = o(n)`, and both rows hold.

Convert `o(n)` statements to `Tendsto (varD/n)` with `Asymptotics.IsLittleO.tendsto_div_nhds_zero`.

### L15 `half_le_of_expE_finite` (E, given the above)

`E|E| < ∞`, then L13′ gives `Var = o(n)`, then L16′ gives `tailD → 0`, then `chivalue` gives `1/2 ≤ p`. This needs neither L1 nor L7, part 2.

---

## 3. P4 `bottleneck_finite`

**Hypothesis.** `E|E| < ∞`. Then L6 (4) and (5) (Fractions.lean, in progress) give that `O_1` and `B_1` are a.s. finite, with `E|X(-O_1,0)|, E|X(1,B_1)| < ∞`. L15 gives `p ≥ 1/2 > 0`.

If `p = 1` the matchup words below are always `∅` (an `F` never fails while burgers remain), and only P4.7's "level > 0, O-index ≥ 1" part is needed. Assume `p < 1` below.

**P4.0 (blocks; exists).**
- `β^{(i)} := leftBlock Otime X (i-1)` are i.i.d. all-burger words and `ω^{(j)} := rightBlock Btime X (j-1)` are i.i.d. all-order words (`O_blocks_iid`, `B_blocks_iid`). The left family is independent of the right family, since they are functions of `X(≤0)` and `X(≥1)` (`indep_inter` or S3(ii)).
- Let `a_i := |X(-O_i,0)| = Σ_{i'≤i}|β^{(i')}|` and `b_j := |X(1,B_j)| = Σ_{j'≤j}|ω^{(j')}|`.
- **Deterministic (E):** `X(-O_i,0)` is the concatenation of the `β`s, and `X(1,B_j)` is the concatenation of the `ω`s (no cancellation). Block lengths can be 0, e.g. `X(-1)X(0) = Cc`.

**P4.1 (reduced form at a matchup; deterministic; E-M).** If `a_i = b_j =: M`, then `X(-O_i,B_j) ∈ {c^s H^s, h^s C^s : s ≥ 0}`.
- *Proof.* Process the orders against the burger stack. If an order fails, no burger of its type remains, then or later, because only orders follow. Since the count is 0, `#orders = #burgers` in the result. Failures of two different types would leave no burgers at all, a contradiction. An `F` never fails while burgers remain.

**P4.2 (update across a segment; deterministic; M).** Let `R = c^s H^s` and let `W₁` (burgers) and `W₂` (orders) satisfy `|W₁| = |W₂| = g`. Then `R' := reduce(W₁ R W₂)` is again of P4.1 form with parameter `s'`, `|s' - s| ≤ g`, and when `g ≤ s`:
`R' = c^{s - #C(W₁) + #c(W₂)} H^{s + #H(W₁) - #h(W₂) - #F(W₂)}`.
The case `R = h^s C^s` is symmetric.

**P4.3 (positivity; E-M).** For every `s ≥ 1`:
- The raw left word `H C^s h` is a single O-block with reduced word `C^s`.
- The raw right word `C h^s c` is a single B-block with reduced word `h^s`.
- Symmetrically, `C H^s c` and `H c^s h` work for the other orientation.

So `P(β = C^s)`, `P(ω = h^s)` and the like are all positive (`prob_segment_eq`-style cylinder computation, Easy2.lean). In particular `P(|β| = k) > 0` and `P(|ω| = k) > 0` for all `k ≥ 1`. (This makes precise the paper's "clearly every possible positive gap length has positive probability".)

**P4.4 (auxiliary i.i.d. model and path-law transfer; M).**
- Let `Ω' := (𝔚_L × 𝔚_R)^ℕ` with law `(ν_L ⊗ ν_R)^{⊗ℕ}` (Mathlib `Measure.infinitePi`), where `ν_L = law(β^{(1)})` and `ν_R = law(ω^{(1)})`.
- The **lagging-advance chain**: state `(V, R, M, i, j)`, started at `V = 0`, `R = ∅`. At step `t`:
  - if `V ≤ 0`, advance the left side using the left component of draw `t`;
  - else advance the right side using the right component.
  - `V = a_i - b_j` is updated by the block length.
- The **real chain** uses consecutive blocks `β^{(i+1)}` and `ω^{(j+1)}` instead. Each finite path of used blocks has probability `Π ν(used block)` under both models. For the real chain this follows from `iIndepFun` and `IdentDistrib` of the blocks and left-right independence. Therefore every functional of an a.s. finite stopped path has the same law in both models.
- (b) Build: the finite-path probability formula and the transfer lemma. (c) **M**.

**P4.5 (Stage 1: finite mean time between matchups; M).**
- In the auxiliary model, apply `foster_lyapunov` (FosterLyapunov.lean; its proof uses only the filtration) to `𝒵_t := |V_t|` from a matchup `V_0 = 0`.
- Drift: for `V = v > 0`, `E|v - G_R| - v ≤ -E G_R + 2E[G_R 1{G_R > v}] ≤ -E G_R/2` for `v ≥ C`. The same holds on the left. Note `E G_R ∈ (0,∞)` by P4.3 and L6 (5).
- Hitting 0: `P(V_{t+1} = 0 | V_t = k) ≥ P(G = |k|) > 0` (P4.3).
- Bounded expectation near 0: `≤ C + E G`.
- Conclusion: the number of draws per segment has finite mean. By `wald_hit` (Fractions.lean) or `wald` (Martingales.lean), `E g < ∞`, where `g` is the level increment per segment.

**P4.6 (Stage 2: the word chain at matchups; M-H).**
- In the auxiliary model, the matchup times are stopping times. The segments between them are i.i.d. by `iid_blocks` (Blocks.lean): use the block predicate "the `V`-chain started at 0 returns to 0 exactly at the end".
- So `(g_k, W₁^{(k)}, W₂^{(k)})` is i.i.d. and `s_{k+1} = Φ(s_k, W^{(k)})` (P4.2).
- Set `𝒵_k := s_k + 1{M_k = 0}` for `k ≥ 2`, re-indexed to start at 1. Check the four conditions of `foster_lyapunov`:
  - (1) `E 𝒵 < ∞`, since `s ≤ Σ g`.
  - (2) From `𝒵 = s ≥ 1` with `M > 0`, a one-segment hit uses P4.3. The first left draw is `C^s` and the first right draw is `h^s`, so the segment ends at level `+s` with `R' = ∅`. From `(s = 0, M = 0)`, use left `C` and right `c`.
  - (3) Drift. By P4.2 and swap symmetry (`E #C(W₁) = E g/2`, `E #c(W₂) = E #h(W₂)`), `E[s' - s] = -E #F(W₂)/2 + O(E[g 1{g>s}])`. This is `≤ -E#F(W₂)/4 < 0` for `s ≥ C`. Here `E #F(W₂) > 0` because `p > 0`.
  - (4) `E[s'] ≤ s + E g`.
- Conclusion: `E k* < ∞`, where `k*` is the first `k ≥ 2` with `s_k = 0` and `M_k > 0`. At `k ≥ 2` at least two left draws were used, so `O_i ≥ 1` and `m_- = -O_i < 0`, as the Lean `bottleneckSet` requires.

**P4.7 (assembly; E-M).**
- By Wald, `E M_{k*} = E g · E k* < ∞`.
- In the real model, the first matchup with `R = ∅`, level `> 0` and `i ≥ 2` gives a member of `bottleneckSet` with `K = M`. So `bottleneck X ≤ M^{real}` a.s.
- By P4.4, `M^{real}` and `M'` have the same law. This gives both conjuncts.

**Estimate: H+ (about 2000 lines). Medium-low confidence (cost, not correctness).**

Paper issues:
- The paper's "gaps between matchups are i.i.d. with finite expectation" (l.578) uses ergodic theory of age chains; the plan replaces it with P4.5.
- The paper omits zero-length blocks and the strictness `m_- < 0`.

---

## 4. T1 `brownianlimit`

**Statement (Statements.lean L226).** For every `T > 0`, every family `B : Fin 4 → ℝ≥0 → Ω' → ℝ` of independent `IsBrownianReal` processes, and every bounded continuous `F` on `𝒞 := C(Icc(-T,T), ℝ×ℝ)`:
- the map `X ↦ F(rescaledPath X ε T)` is AE-strongly measurable for every `ε`, and
- `∫ F(rescaledPath X ε T) dμ → ∫ F(bmLimitPath B α T) dP'` as `ε → 0⁺`.

### Cheapest rigorous route

Tightness and the identification of fdd limits are done separately:
- Tightness comes from L12 plus Arzelà-Ascoli, then Prokhorov.
- The fdd limits come from exact block independence plus a characteristic-function Taylor bound.
- A unique-cluster-point argument in `ProbabilityMeasure 𝒞` closes the proof.

No Donsker, martingale CLT, Lindeberg-Feller, Kolmogorov-Chentsov or Skorokhod space is needed. Existence of Wiener measure is not needed either, because the statement quantifies over a given `B`.

### Reductions

**T1.0a (measurability; E).**
- `rescaledPath X ε T` depends on finitely many `Aint X j` (`interpSum` with `L = ⌈T/ε²⌉+1`). Each `Aint X j` is measurable (`measurable_Y`, `measurable_Dwalk`) and countably valued.
- The map from the finite data to `𝒞` is linear and hence continuous. `ε = 0` gives the constant path `0`.
- (b) A lemma that `interpSum` is continuous in the data.

**T1.0b (`bmLimitPath` is AE-measurable; E-M).**
- On the full-measure event where all four `B i` have continuous paths (`IsBrownianReal.cont`), `bmLimitPath` is the uniform limit of piecewise-linear interpolations on dyadic grids. These are measurable by the same argument as T1.0a.
- Apply `aemeasurable_of_tendsto_metrizable_ae`. Here `𝒞` is metrizable via `ContinuousMap.instPseudoMetricSpace`, and the evaluations are measurable via `ContinuousMap.borel_eq_iSup_comap_eval`.

**T1.0c (formulation; E).**
- Let `ν_ε := law_μ(rescaledPath · ε T)` and `ν_∞ := law_{P'}(bmLimitPath)` as `ProbabilityMeasure 𝒞`. By `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, the goal is `Tendsto ν (𝓝[>]0) (𝓝 ν_∞)`.
- Write `λ := ε^{-2}` and `f_λ(t) := λ^{-1/2} A_{λt}` (`rescaledPath_apply`, Words.lean).
- It suffices to handle sequences `ε_k ↓ 0` (`tendsto_iff_seq_tendsto`). This makes Mathlib's ℕ-indexed `tendstoInDistribution_iff_tendsto_charFun` directly usable.

### Tightness

**T1.1 (increment bound; E).** For `a < b`, `‖A_b - A_a‖_∞ ≤ |X(a+1,b)|` (S4).

**T1.2 (modulus of continuity; M).** Let `ω_f(δ) := sup_{|s-t|≤δ}‖f(s)-f(t)‖`. For `δ ∈ (0,1)`, `η > 0` and all `λ ≥ 1`:
`μ(ω_{f_λ}(δ) > 4η) ≤ 1{√δ > η} + (2T/δ + 2)·C₁·exp(-C₂η/(2√δ))`.
- *Proof.* If `λ < 1/δ`, the path has slope `≤ √λ`, so `ω ≤ δ√λ ≤ √δ`.
- Otherwise cover `[-T,T]` by grid intervals of length `δ`. Each step of `ω` is bounded by `2 max` over two adjacent intervals of the sup-increment from the left endpoint. Each such sup is bounded by `max_{i ≤ 4δλ}|X(s+1,s+i)|/√λ`.
- By stationarity (`mp_shiftBy`) and `wordlength`, each exceeds `η` with probability `≤ C₁e^{-C₂η/(2√δ)}`. Take a union bound.

**T1.3 (compact sets and Prokhorov; M).**
- Let `K := {f ∈ 𝒞 : f 0 = 0, ω_f(δ_m) ≤ 2^{-m} for all m ≥ m₀}`. It is closed, equicontinuous and pointwise bounded, hence compact. Transfer `BoundedContinuousFunction.arzela_ascoli₂` along the isometry `C(K,E) ≃ (K →ᵇ E)`, or use `ArzelaAscoli.isCompact_of_equicontinuous`.
- Choosing `δ_m` by T1.2 gives `sup_λ ν_λ(Kᶜ) ≤ ε'`. So `{ν_{ε_k}}` is tight (`isTightMeasureSet_iff_exists_isCompact_measure_compl_le`) and has compact closure (`isCompact_closure_of_isTightMeasureSet`).
- Note `f_λ(0) = 0` (`Cwalk_zero_Dwalk_zero`).

### Finite-dimensional distributions

Fix `-T ≤ t_0 < … < t_r ≤ T` with `0 ∈ {t_i}`. Write `I_i := (⌊t_{i-1}λ⌋, ⌊t_iλ⌋] ∩ ℤ` and `Δ_i := A_{⌊t_iλ⌋} - A_{⌊t_{i-1}λ⌋} = Σ_{n∈I_i}(disc Y(n), ξ_n)` (`walk_sub_walk`).

**T1.4 (local increments; E-M).** For a finite interval `I = [a,b]`, define `A^{loc}(I) := Σ_{n∈I}(disc^{loc}_I(n), ξ_n)`, where:
- `disc^{loc}_I(n) = (Y X n).disc` if `X n ≠ F` or `φ(n) ∈ I`;
- `disc^{loc}_I(n) = 0` otherwise.

Then:
- (i) `A^{loc}(I)` is a function of `X|_I`. Use `isMatch_congr` (Words.lean) and `isMatch_iff_finMatch` (Reduction.lean).
- (ii) `‖A(I) - A^{loc}(I)‖ ≤ #F(ord(a,b))`. The unmatched `F`s are exactly the `F`s of `ord(a,b)` by `window_toWord_eq_unmatched`.
- (iii) For disjoint `I_1, …, I_q`, the `A^{loc}(I_l)` are independent (S3(ii)). Translates are identically distributed (S3).
- (iv) `E A^{loc}(I) = 0`, by the swap for the first coordinate and `E ξ = 0` for the second.

**T1.5 (moments; M).** Let `ℓ := |I|`. Then:
- `E 𝒞_ℓ² = ℓ`;
- `E[𝒟_ℓ𝒞_ℓ] = 0` (swap: `Dwalk_swap`, `measurePreserving_swapSeq`);
- `E 𝒟_ℓ²/ℓ → α` (**L1**);
- `E‖A_ℓ‖³ ≤ C ℓ^{3/2}` (S4 moments).

If `p ≤ 1/2`, so that `χ = 2` by L1, also `E‖A(I) - A^{loc}(I)‖^q/ℓ^{q/2} → 0` for `q = 1, 2`:
- `q = 1` is S7 and S5;
- `q = 2` uses `E a² ≤ √(E a · E b³)` with `a = #F/√ℓ ≤ b = |X|/√ℓ`.

Hence `Cov(A^{loc}(I))/ℓ → diag(α,1)` and `sup_ℓ E‖A^{loc}(I)‖³/ℓ^{3/2} < ∞`.

**T1.6 (Taylor bound for characteristic functions; new, generic; M).**
- (i) `|e^{ix} - 1 - ix + x²/2| ≤ |x|³` for real `x`. Use `Complex.exp_bound` for `|x| ≤ 1`, and the crude bound otherwise.
- (ii) For `|u|, |v| ≤ 1`, `|u^k - v^k| ≤ k|u - v|`.
- (iii) Consequently, if `W` is real with `E W = 0`, `E W² = σ²` and `E|W|³ ≤ ρ`, then for fixed `k` and `s`: `|φ_W(s/√k)^k - e^{-s²σ²/2}| ≤ (|s|³ρ + s⁴σ⁴)/√k`. Use `v = e^{-s²σ²/(2k)}` and `|e^{-y} - 1 + y| ≤ y²`.
- This replaces the triangular-array CLT. (a) `Complex.exp_bound`, `charFun_apply_real`, `norm_charFun_le_one`.

**T1.7 (fdd convergence; H−).** `λ^{-1/2}(Δ_1, …, Δ_r) ⇒ ⊗_i N(0, (t_i - t_{i-1})·diag(α,1))` as `λ → ∞`.
- *Case `p ≤ 1/2`.* Fix `θ ∈ (ℝ²)^r` and `k`.
  1. Split each `I_i` into `k` consecutive sub-blocks of length `⌊|I_i|/k⌋`, plus a remainder of length `< k`.
  2. Replace `Δ_i` by the sum of the sub-block local increments. By T1.4(ii) and T1.5, the `L¹` error divided by `√λ` is `≤ (k+1)·o(√(λ/k))/√λ + k/√λ → 0`. So `|E e^{iΣθ_i·Δ_i/√λ} - E e^{i(Σ local)/√λ}| → 0`, using `|e^{ix} - e^{iy}| ≤ |x - y|`.
  3. By T1.4(iii), the second expectation factorises into `Π_i φ_{W_{ℓ_i}}(√(ℓ_i k/λ)/√k)^k`, where `W_ℓ := θ_i·A^{loc}_ℓ/√ℓ`.
  4. By T1.6(iii) and T1.5, its distance to `Π_i exp(-(t_i - t_{i-1})(αθ_{i,1}² + θ_{i,2}²)/2)` has `limsup ≤ C/√k`.
  5. Let `k → ∞`. Then apply Lévy (`tendstoInDistribution_iff_tendsto_charFun` on `EuclideanSpace ℝ (Fin r × Fin 2)`, or on ℝ together with `tendstoInDistribution_iff_tendstoInDistribution_inner`).
- *Case `p ≥ 1/2`.* Here `α = 0`.
  - `E|θ_D·𝒟(I_i)|/√λ ≤ |θ|√(varD p |I_i|/λ) → 0` (L1 and stationarity), so the `𝒟`-part can be dropped from the characteristic function.
  - The `𝒞`-part has exactly i.i.d. `±1` increments. Use the same block argument with zero error, or Mathlib `tendstoInDistribution_inv_sqrt_mul_sum` per interval plus independence (`IndepFun.charFun_map_add_eq_mul`).
- Also `‖f_λ(t_i) - λ^{-1/2}A_{⌊t_iλ⌋}‖ ≤ λ^{-1/2}`, so the fdds of `ν_λ` have the same limit.

**T1.8 (fdd of the limit; M).**
- The vector of increments of `bmLimitPath` at the same times has exactly this Gaussian law. Inputs: `IsPreBrownianReal.hasIndepIncrements`, `IsPreBrownianReal.hasLaw_sub`, `IsPreBrownianReal.eval_zero_ae_eq_zero`, `charFun_gaussianReal`, and independence of the four `B i` (`hind`).
- For negative times, the increment of `t ↦ B_2(α|t|)` over `[t_{i-1}, t_i] ⊆ (-∞,0]` is minus an increment of `B_2` over `[α|t_i|, α|t_{i-1}|]`.
- For `α = 0`, `gaussianReal 0 0 = dirac 0`.

**T1.9 (laws on `𝒞` are determined by their fdds; M).**
- Push both measures to `Icc(-T,T) → ℝ×ℝ` along the injective coercion. By `ContinuousMap.borel_eq_iSup_comap_eval`, Borel on `𝒞` is the comap of the product σ-algebra.
- Apply `ProbabilityTheory.map_eq_iff_forall_finset_map_restrict_eq` (Probability/Process/FiniteDimensionalLaws.lean).
- For each finite set, the restricted law is the image of the increment vector, which is determined by T1.8.

**T1.10 (assembly; E-M).**
- By T1.3, `ν_{ε_k}` eventually lies in a compact set. Let `ν` be any cluster point.
- For each finite time set, the projection `π_*` is continuous on `ProbabilityMeasure` (`ProbabilityMeasure.continuous_map`). So `π_*ν` is a cluster point of a convergent sequence and equals the T1.7 limit. That limit equals `π_*ν_∞` by T1.8.
- By T1.9, `ν = ν_∞`. Conclude with `IsCompact.tendsto_nhds_of_unique_mapClusterPt`.

### Mathlib gaps for T1 (all buildable; none is deep)

- **(G1)** Tightness criterion in `C(K,ℝ²)` through the modulus of continuity: T1.3 from `arzela_ascoli₂` and Prokhorov.
- **(G2)** fdd-uniqueness for measures on `C(K,E)`: T1.9.
- **(G3)** Uniform Taylor bound and the `u^k - v^k` lemma: T1.6. `taylor_charFun_two` is only for a fixed law.
- **(G4)** A k-fold independence lemma for disjoint coordinate blocks of `Measure.infinitePi`.
- **(G5)** Increment laws of `bmLimitPath`.
- **(G6)** AE-measurability of `bmLimitPath`.

Also **not needed**:
- Kolmogorov-Chentsov: `IsKolmogorovProcess` exists only as a definition anyway;
- Donsker;
- the multivariate CLT;
- the martingale CLT;
- Wiener measure.

**Dependencies.** L1 (hence L2, L13 and L16), L12 `wordlength`, L14 (only through L1 for `p ≥ 1/2`, not used directly), S1, S2, S5, S6, S7. T1 does **not** need L7, part 2, L15 or `E|E| = ∞`.

**Estimate: H+ (about 3500 lines). Medium confidence.**

---

## 5. R1 `generalization`

**Statement (Statements2.lean L467).**
- If `p ≤ 1/2`, then for every valid `S₀` the one-sided version of T1 holds for `AfromInt S₀`.
- If `p > 1/2`, the same holds for every valid well-balanced `S₀`.

**R1.0 (one-sided T1; E).** Restriction `𝒞_{[-T,T]} → C([0,T])` is continuous, and the law of the restriction of `bmLimitPath` is that of `bmLimitPathPos B∘(0,1)` (T1.9-type argument). So T1 gives the stationary one-sided statement, also for `2T` in place of `T`. Convergence together, for normed `C([0,T], ℝ²)`, is Mathlib `tendstoInDistribution_of_tendstoInMeasure_sub`. So it suffices that `sup_{j≤n}|Dfrom S₀ X j - S₀.tip.1 - 𝒟_j| = o_P(√n)`. Note that `Cfrom S₀ X j - S₀.tip.2 = 𝒞_j` exactly.

**R1.1 (shared-top coupling; deterministic; M).**
- Run two valid stacks `S, S'` on the same word `x_1…x_n`. Each `S.run(x_{≤i})` is (base) `++ bur(1,i)`, with the same top part `bur(1,i)` in both runs.
- The `𝒟`-increments agree at step `i` unless `x_i = F` and `bur(1,i-1) = []`. In that case they differ by at most 2.
- Hence `sup_{j≤n}|Δ_j(S) - Δ_j(S')| ≤ 2N_n`.
- The stationary walk is `S^{st}.run` for `S^{st} := topStack(…)` by the `bridge` lemma (InfStacks.lean), so `𝒟_j` is such a run. (a) `bridge`, `TopAgree`, `consume_top`, `push_top`, `step_toSym_stack` (InfStacks.lean).

**R1.2 (`p ≤ 1/2`; E).** `χ = 2` (L1), so `E N_n = o(√n)` (S6 and S7). Combine with R1.1 and R1.0. This covers `p = 1/2`, which the paper's own argument (l.758) does not.

**R1.3 (`p > 1/2`, localisation and depth; M).**
- (i) If no burger at depth `≥ L` of `S` is eaten during `n` steps, the run depends only on the top `L` of `S`, and the bottom is translated rigidly. This is the content behind `depOn_Phi` and `wordlength_det_stack` (Stacks.lean), generalised from the alternating stack.
- (ii) For every stack, the deepest eaten depth satisfies `d^S ≤ 2|ord(1,n)| + |T^S(d^S)|`. The proof is L13.1(ii) and (v), restated for `EStack.run`.
- With `S₀` well balanced (deterministic `T^{S₀}(ℓ) = o(ℓ)`) and `S^{st}` a.s. balanced (L7a, since `E|E| < ∞` for `p > 1/2` by L1 and `expEfinite`), both depths are `≤ 4a√n` with high probability.

**R1.4 (sandwich via L8; M).**
- Let `L := ⌈5a√n⌉` and `h := 2⌈η√n/2⌉`. Replace both stacks below depth `L` by the same alternating tail, and translate the stationary one by `±h`.
- With high probability, `sup_{ℓ≤L}(|T^{st}(ℓ)| + |T^{S₀}(ℓ)|) ≤ h`, which gives `S₀' ≤ S^{st}' + (h,0)` and `S^{st}' - (h,0) ≤ S₀'`. **`monotonicity`** (Stacks.lean) then gives `|Δ_j(S₀) - 𝒟_j| ≤ h` for `j ≤ n`.
- Since `η` is arbitrary and L14 gives `sup|𝒟_j| = o_P(√n)`, the claim follows.

**Estimate: H (about 1200 lines after T1). Medium confidence.**

---

## 6. U14 `logprobtozero` (elementary)

Let `u_N := μ{X(1,N) = ∅}`.

**U14.1 (supermultiplicativity; E).** `u_{N+M} ≥ u_N u_M`. Use independence of disjoint blocks (`indep_inter`), stationarity, and `reduce (v ++ w) = ∅` when both reduce to `∅` (P1: `reduce_eq_of_conGen` or the `Reduced.step` fold). Also `u_2 ≥ (1/4)((1-p)/4 + p/2) > 0` (`prob_segment_eq`, Easy2.lean). Hence `u_{2m} > 0`, and the logarithm is finite.

**U14.2 (completion; deterministic; E-M).** For any word `w`, let `reduce w = (o, β)`.
- Let `P(w)` be the burger word that fills `o` in reverse order (for `F` take `C`).
- Let `Q(w) := F^{|β|}` if `p > 0`, else the typed orders reversing `β`.
- Then `reduce(P(w) ++ w ++ Q(w)) = ∅`.

**U14.3 (lower bound; M).**
- Choose `a` with `C₁e^{-C₂a} ≤ 1/2` (`wordlength`) and let `L := ⌈a√n⌉`.
- Some pair `(ℓ₁, ℓ₂) ∈ [0,L]²` has `μ(|o| = ℓ₁, |β| = ℓ₂) ≥ 1/(2(L+1)²)`.
- Summing the cylinder identity `μ(X(1..ℓ₁) = P(w), X(ℓ₁+1..ℓ₁+n) = w, X(ℓ₁+n+1..) = Q(w)) = μ_n(w)·4^{-ℓ₁}·q^{ℓ₂}` over such `w`, with `q = max((1-p)/4, p/2) ≥ 1/6`, gives `u_{n+ℓ₁+ℓ₂} ≥ 6^{-2L}/(2(L+1)²)`.
- For even `M`, choose `n := M - 2⌈a√M⌉ - 2`. Then U14.1 with `u_2` bridges the even gap of size `O(√M)`, and `log u_M ≥ -C√M - 2log M`.

**U14.4 (conclusion; E).** `0 ≥ log u_{2m}/(2m) ≥ -(C√(2m) + 2log(2m))/(2m) → 0`.

**Estimate: M (about 450 lines). High confidence.** The paper's use of T1 (l.886) is unnecessary.

---

## 7. U15 `infinite_volume_limit` (elementary, given U14)

Let `S ⊆ [s₋, s₊]` with `r := s₊ - s₋ + 1`, `A := {X : X(i) = v(i) for all i ∈ S}`, `N = 2m`, `ℰ_N := {X(1,N) = ∅}` and `F_N := N^{-1}Σ_{k=1}^N 1_A(shiftBy k X)`.

**U15.1 (E).** The Lean left-hand side equals `E_μ[F_N | ℰ_N]` (linearity of `cond`). Also `E F_N = μ(A)` (`mp_shiftBy`).

**U15.2 (Hoeffding by residue classes; M).**
- For each residue `c mod r`, the indicators `1_A(θ_k X)` with `k ≡ c` depend on disjoint coordinate windows. So they are i.i.d. Bernoulli`(μ A)` (S3(ii)).
- By Hoeffding (`measure_sum_ge_le_of_iIndepFun` with `hasSubgaussianMGF_of_mem_Icc`), `μ(|F_N - μ A| > η) ≤ 2r·exp(-2η²N/r²)`.

**U15.3 (conclusion; E).** `|E[F_N|ℰ_N] - μ A| ≤ η + μ(|F_N - μA| > η)/u_N ≤ η + 2r·exp(-2η²N/r² + o(N)) → η`, by U14.

**Estimate: M (about 350 lines). High confidence.** No Cramér or Sanov is needed.

---

## 8. Places where the paper is false or incomplete (for these statements)

1. **l.713-743 (L16).** The hypothesis `χ ≠ 2` is superfluous. The Bessel-3 and RN steps are sketches; replace them with §1.
2. **l.701 (L13).** "Agree except top `a√n`" does not follow from `l.wordlength` alone. It needs L13.1(ii) and (v) plus L7.
3. **l.754 (T1).** "Infinitely divisible, finite variance and mean zero ⇒ Gaussian" is **false**: a centred Poisson variable is a counterexample. It needs negligibility of the pieces in the form of a third-moment bound, which L12 provides. The subsequence bookkeeping is also missing.
4. **l.758 (R1 at `p = 1/2`).** The justification given only covers `p < 1/2`. The claim itself is true (§5, R1.2).
5. **l.574-585 (P4).**
   - The gap lengths can be 0.
   - The claim "gaps between matchups are i.i.d. with finite mean" needs a proof (P4.5).
   - The drift is exactly `-E#F(W₂)/2 + o(1)` (P4.2).
   - The `m_- < 0` strictness needs an extra index condition.
6. **l.886 (U14) and l.888 (U15).** These use far more machinery (T1, Cramér) than necessary.

---

## 9. Recommended order of attack and realistic assessment

1. **S1, S2, S5, S6** (shared walk lemmas). About 500 lines. Unlocks L16′ and S7.
2. **L16′, then L16 verbatim.** High confidence.
3. **U14, then U15.** Independent of everything above except L12. High confidence; a good parallel task.
4. Finish **L6 (4) and (5)** and **L7a** (already planned in Fractions.lean), then **L13.1-L13.4, giving L13′**. This gives **L13, L2, L1 and L15** by short assembly. High confidence after L6.
5. **S7, then T1** in this order: T1.0, T1.1-T1.3 (tightness, which can be done in parallel with step 4), T1.4-T1.7 (needs L1), T1.8-T1.10. Medium confidence, mostly engineering in `ProbabilityMeasure C(K, ℝ×ℝ)`.
6. **R1**: R1.1-R1.2 first (`p ≤ 1/2`), then R1.3-R1.4. Medium confidence.
7. **P4** last. It is independent of T1, so it can run in parallel after L6 and L15. Medium-low confidence, because of its length.

**Realistic outcome.**
- L16, L2, L1, L13, L15, U14 and U15 are very likely completable: all of them reduce to elementary arguments on top of proved infrastructure (L12, L14, V2-V6, the blocks machinery).
- T1 is completable without new deep infrastructure, but it is the largest single item.
- R1 follows T1 at moderate extra cost.
- P4 is correct and elementary as planned, but long. It is the most likely item to remain open under a tight budget.
