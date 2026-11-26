# Formalization Blueprint: Sheffield, "Quantum gravity and inventory accumulation"

Source: `source/hamburger.tex` (1004 lines). Line numbers refer to that file.

Notation: alphabet `Θ = {C, H, c, h, F}` (cheeseburger, hamburger, cheeseburger order,
hamburger order, flexible order). The paper writes `F` as `\x`. `X : ℤ → Θ` is i.i.d. with
law `(1/4, 1/4, (1-p)/4, (1-p)/4, p/2)`, and `μ` is the product measure on `Ω = Θ^ℤ`.
`X(a,b)` is the reduced form of `X(a)…X(b)`. `C(·)` is the net count (#burgers - #orders),
written `\cou`. `D(·)` is the discrepancy (#H + #c - #C - #h), written `\dis`.

Difficulty scale:
- EASY: finite combinatorics or algebra (Sonnet-level).
- MEDIUM: nontrivial, but self-contained with Mathlib.
- HARD: needs Opus, a long proof, or probability infrastructure that is buildable from Mathlib.
- INFRA-BLOCKED: needs machinery very likely absent from Mathlib, such as Brownian motion, Donsker/functional CLT, tightness in C[0,T], Bessel-3, Cramér/Sanov, planar-map topology, or ergodic theory of the Bernoulli shift.

Mathlib availability (as best known; verify before relying on it):
- Likely present: conditional expectation, martingales/filtrations, optional stopping for *bounded* stopping times, Doob maximal inequality, strong LLN (`ProbabilityTheory.strong_law_ae`), Kolmogorov 0-1 law, independence API, `Measure.pi`, and probably `Measure.infinitePi` (the countable product), convergence in probability/measure, uniform integrability, and weak convergence of `ProbabilityMeasure`.
- Partial or uncertain: Hoeffding's lemma, CLT, characteristic functions.
- Absent: Brownian motion, Donsker, functional CLT, Bessel processes, Cramér/LDP, SRW recurrence as a packaged lemma, Hewitt–Savage, ergodicity of the shift, planar maps.

---

## 1. Statements

### Section 2.1: the semigroup (lines 178-238)

**P1 `p.reducedword`** (Prop, l.188)
- Statement: Let `G` be the monoid `FreeMonoid Θ` modulo `Cc = Hh = CF = HF = 1`, `Ch = hC` and `Hc = cH`. Call a word *reduced* if it is (orders)++(burgers). Then every word is equivalent to exactly one reduced word `W̄`, so `G ≃ {reduced words}`.
- Proof route: define `W̄` by a left fold of a one-symbol `step`. Show that `step` respects each relation on every reduced word (a 6-case check). Show that `reduce` is the identity on reduced words.
- Depends on: none. Outside: none (`Con`/`PresentedMonoid` from Mathlib is optional). Difficulty: **EASY**.

**U1 reverse-direction reduction** (unnumbered, l.221-237)
- Statement: `X(-k,0)` can equally be computed by a right-to-left fold, where a new burger cancels the leftmost matching order. Along the left-to-right fold the order stack of `X(1,k)` is monotone non-decreasing in `k`; along the right-to-left fold the burger stack of `X(-k,0)` is monotone non-decreasing.
- Depends on: P1. Difficulty: **EASY**.

**U2 match characterization** (unnumbered, l.249-260)
- Statement: The match `φ(m)=n` (for `m<n`) holds iff `X(m)` is a burger and `n` is the least `n>m` such that `X(m,n)` contains no burger of type `X(m)`. Equivalently, one of four cases holds: `H … h` with middle word in `{C,c}*`; `C … c` with middle word in `{H,h}*`; `H … F` with middle word in `c*`; `C … F` with middle word in `h*`.
- "Middle word" means the reduced form `X(m+1,n-1)`. The match does not depend on `X` outside `[m,n]`, and it is unique.
- Depends on: P1, U1. Difficulty: **EASY-MEDIUM**.

### Section 2.2: matches in random infinite words (lines 240-291)

**P2 `p.allmatched`** (Prop, l.279)
- Statement: `μ`-a.s., for every `m ∈ ℤ`, `φ(m) ∉ {±∞}`, so `φ` is an involution of `ℤ`.
- Proof route: The partial sums of `C` form a SRW, whose liminf is `-∞` a.s. Hence a.s. either all `C`s are consumed or all `H`s are consumed. Both events are shift-invariant, so a 0-1 law and H/C symmetry give probability 1 to each. The order case follows by the reverse argument.
- Depends on: U1, U2.
- Outside: SRW recurrence (`liminf S_n = -∞` a.s.). This can be derived via gambler's ruin with bounded optional stopping. A 0-1 law for shift-invariant events of an i.i.d. sequence. This is not in Mathlib. It can be proved by approximating with cylinder sets plus Kolmogorov 0-1, or via Hewitt–Savage.
- Difficulty: **HARD** (borderline INFRA because of the 0-1 law).

**P3 `p.finiteunmatched`** (Prop, l.290)
- Statement: `X(1,n)` is exactly the subsequence of `X(1..n)` at positions `k` with `φ(k) ∉ [1,n]`: unmatched orders in order of appearance, then unmatched burgers in order of appearance.
- Depends on: P1, U2. Difficulty: **EASY-MEDIUM**. It is a deterministic finite statement: formalize it for finite lists with a finite matching, then transfer it to `ℤ`.

**U3 infinite stacks** (unnumbered, l.295-309)
- Statement: `X(-∞,n)` is the sequence of `k ≤ n` with `φ(k) > n`, and `X(n,∞)` is the sequence of `k ≥ n` with `φ(k) < n`. Each is a.s. infinite, and each is the monotone limit of the burger/order stacks of `X(m,n)` as `m → -∞` (respectively of `X(n,m)` as `m → ∞`).
- Depends on: P2, P3, U1. Outside: Borel–Cantelli or "a run of k+1 orders occurs a.s.". Difficulty: **MEDIUM**.

### Section 2.3: walk and main theorem (lines 293-351)

**D1 `andef`** (Def, l.323), together with the definition of `Y` (l.317)
- Statement: `Y(n) = X(n)` if `X(n) ≠ F`. Otherwise `Y(n)` is `c` or `h` according to whether `X(φ(n))` is `C` or `H`. `C_0 = D_0 = 0`, with increments `C(Y(n))` and `D(Y(n))`. `A_n = (D_n, C_n)`, extended to real times by linear interpolation. For `n ≥ 0`: `C_n = C(Y(1,n))`. For `n < 0`: `C_n = -C(Y(n+1,0))`.
- Depends on: P2 (for `Y` to be well defined; in Lean, use a junk value off the null set) and U2. Difficulty: **EASY** (the definition) and **EASY-MEDIUM** (the identity `Y(a,b)` = `X(a,b)` with each `F` replaced by its resolved letter).

**T1 `t.brownianlimit`** (Thm, l.333)
- Statement: As `ε → 0`, the process `ε A_{t/ε²}` converges in law, uniformly on compacts, to `(B¹_{αt}, B²_t)`, where `B¹, B²` are independent standard BMs and `α = max(1-2p, 0)`.
- Depends on: L1, L14, L15, L9, L13, L5 (proof at l.746-755).
- Outside: Brownian motion. Weak convergence in C[0,T] with tightness (Arzelà–Ascoli/Prokhorov). Infinitely divisible laws, in particular Lévy–Khintchine: "mean zero, infinitely divisible, finite variance ⇒ Gaussian". The fact that independent Gaussian increments characterize BM.
- Difficulty: **INFRA-BLOCKED**.

**R1 `r.generalization`** (Remark, l.757)
- Statement: T1 holds for arbitrary `S_0` if `p ≤ 1/2`, and for well-balanced `S_0` if `p > 1/2`.
- Not proved in the paper. Difficulty: **INFRA-BLOCKED**. Skip it.

### Section 3.1: variance calculation (lines 363-423)

Here `J` is the least `j ≥ 1` such that `X(-j,-1)` contains a burger, and `χ = E|X(-J,-1)|`.

**V1 (e.diswordlength, l.381)**
- Statement: `X(-J,-1)` consists of `k ≥ 0` orders of one type followed by one burger of the opposite type. So `|X(-J,-1)| = |D(-J,-1)| = 2 - C(-J,-1)`.
- Depends on: P1, U1. Difficulty: **EASY** (deterministic).

**V2 (e.chidef, l.382)**
- Statement: `χ ∈ [1,2]`.
- Depends on: V1. Outside: optional stopping for an *unbounded* stopping time of a martingale bounded above. Mathlib has only bounded stopping times; extend via `J ∧ n` plus Fatou or monotone convergence. `J < ∞` a.s. by SRW recurrence.
- Difficulty: **MEDIUM**.

**V3 (e.chi2, l.386)**
- Statement: `χ = 2` iff `lim E[C(-n,-1) 1_{J>n}] = 0`.
- Depends on: V1, V2. Difficulty: **MEDIUM**.

**V4 (e.zeroexpdis l.388, e.disJ l.390)**
- Statement: `E D(-J,-1) = 0` (by H/C symmetry), and `χ = 2` implies `E[|D(-n,-1)| 1_{J>n}] → 0`.
- Depends on: V1-V3. Outside: a measure-preserving H/C swap involution on `Ω`. Difficulty: **MEDIUM**.

**V5 (e.disexp l.391, e.disbound l.394, e.varwithpast l.396)**
- Statement: `E[D(0) D(-J,-1)] = -χp/2`. Moreover, if `E[|D(-n,-1)| 1_{J>n}] → 0`, then `E[D(0) D(-n,-1)] → -χp/2`.
- Depends on: V1, V4, U2. Outside: a conditional symmetry argument, i.e. swapping H/C on `X(-J..0)` independently of the past (strong-Markov-type independence at the stopping time `J`). Difficulty: **HARD**.

**V6 (e.varlimit l.398, e.p12 l.400, e.varwithpast2 l.405, e.chivalue l.406)**
- Statement: `Var D_n = n - χpn + o(n)` whenever the tail condition of V5 holds. So `χ = 2` implies `p ≤ 1/2` and `Var D_n = (1-2p)n + o(n)`. `Var D_n = o(n)` together with the tail condition implies `χ = 1/p` and `p ≥ 1/2`.
- Depends on: V5, stationarity of `Y`. Outside: Cesàro averaging of correlations. Difficulty: **MEDIUM** (given V5).

**L1 `l.pchivariance`** (Lemma, l.366)
- Statement: If `p ≤ 1/2` then `χ = 2` and `Var D_n / n → 1-2p`. If `p ≥ 1/2` then `χ = 1/p` and `Var D_n / n → 0`.
- Depends on: V4, V6, L2. Difficulty: **MEDIUM** as a logical assembly from V4, V6 and L2. Inherits INFRA-BLOCKED through L2.

**L2 `l.chigives`** (Lemma, l.412)
- Statement: If `χ ≠ 2` then `Var D_n = o(n)` and `E[|D(-n,-1)| 1_{J>n}] → 0`.
- Depends on: L14, L16 (it is literally their conjunction). Difficulty: **INFRA-BLOCKED** (via L16).

### Section 3.2: finite expectation criteria (lines 425-457)

**L3 `l.finitelystoppedexpectedsum`** (Lemma, l.428, Wald)
- Statement: If `Z_i` are i.i.d., `E|ψ(Z_1)| < ∞`, and `T` is a stopping time with `E T < ∞`, then `E Σ_{j≤T} ψ(Z_j) = E ψ(Z_1) · E T` (in particular it is finite).
- Depends on: none. Outside: independence of `Z_j` and `{T ≥ j}`, and Tonelli for sums. Difficulty: **MEDIUM** (good first probability target).

**L4 `l.finiteexpectationtozero`** (Lemma, l.437, Foster–Lyapunov)
- Statement: Let `𝒵_n ∈ ℕ` be adapted, with: `E 𝒵_1 < ∞`; `P(𝒵_{n+1} = 0 | ℱ_n) ≥ p_k` on `{𝒵_n = k}`; drift `≤ -c` on `{𝒵_n ≥ C}`; `E[𝒵_{n+1} | ℱ_n] < b` on `{𝒵_n < C}`. Then `E[min{n : 𝒵_n = 0}] < ∞`.
- Typos in the source: The conditioning should be on `Z_1..Z_n`, not `Z_1..Z_k`. The proof's `δ^{k-1}` should be `(1-δ)^{k-1}`. `β` should be `(b+c)/c`.
- Depends on: none. Outside: bounded optional stopping for supermartingales, and conditional expectations at stopping times. Difficulty: **HARD**.

### Section 3.3: excursion words (lines 459-586)

**U4 excursion facts** (unnumbered, l.463-469)
- Here `K` is the least `k ≥ 0` with `C(1,k+1) < 0`, and `E = X(1,K)`.
- Statements: (a) `E` contains no `F`. This is deterministic and **EASY**. (b) If `p = 1` then `E = ∅`. **EASY**. (c) The law of `K` is the SRW hitting time of `-1`, and `E K = ∞`. **MEDIUM**.

**U5 excursion decomposition** (unnumbered, l.472-474)
- Statement: The record-minimum symbols `V_i` (`i ≠ 0`) and excursion words `E_i` are independent. The `E_i` are i.i.d. with the law of `E`. `V_{i<0}` is uniform on `{C,H}`, and `V_{i>0}` has law `((1-p)/2, (1-p)/2, p)` on `{h,c,F}`. `E_1` and `E_{-1}` have the same law (by time reversal of SRW excursions).
- Depends on: U4, P1. Outside: i.i.d. block decomposition at successive stopping times (strong Markov for i.i.d. sequences). This is not in Mathlib; it is a reusable lemma worth building. Difficulty: **HARD**.

**L5 `l.expEfinite`** (Lemma, l.486)
- Statement: If `χ < 2` then `E|E| < ∞`, and each of `C, H, c, h` has expected count `E|E|/4` in `E`.
- Depends on: V1, V2, U5. Outside: SLLN, optional stopping (bounded above, unbounded time), and i.i.d. blocks `X(-J_{k+1}, -J_k-1)`. Difficulty: **HARD**.

**U6 renewal sequences `O_m, B_m, L_m, R_m, L^H_m, R^H_m`** (definitions, l.499-509)
- These are definitions. The i.i.d. block property of each is a claim of the same type as U5.
- Typo in the source: `L^H_j` should be `L^H_m`. Difficulty: **EASY** (definitions) and **HARD** (i.i.d. blocks; reuse the U5 infrastructure).

**L6 `l.finiteexpectationequivalence`** (Lemma, l.512)
- Statement: The following are equivalent: (1) `E|E| < ∞`; (2) `E|X(-L^H_1,0)| < ∞`; (3) `E|X(1,R^H_1)| < ∞`; (4) `O_1 < ∞` a.s. and `E|X(-O_1,0)| < ∞`; (5) `B_1 < ∞` a.s. and `E|X(1,B_1)| < ∞`.
- Depends on: L3, L4, U5, U6, plus the recursion `H(m) = max(H(m-1) - h_m, 0) + o_m` (e.deltahm, l.526; **EASY**, deterministic). Difficulty: **HARD** (five implications, each a Foster–Lyapunov application).

**L7 `l.stackfraction`** (Lemma, l.551)
- Statement: If `E|E| < ∞`, then the fraction of `H` among the top `n` elements of `X(-∞,0)` tends to 1/2 a.s., and the fractions of `c, h, F` among the first `n` elements of `X(1,∞)` converge a.s. to positive constants (except at `p = 1`). If `E|E| = ∞`, the fraction of `F` in `X(1,∞)` tends to 0 a.s.
- Depends on: L6, U3, U6. Outside: SLLN (in Mathlib), and the renewal-reward theorem (an easy consequence of SLLN). Difficulty: **HARD**.

**P4 `p.bottleneck`** (Prop, l.564)
- Statement: If `E|E| < ∞`, then the least `K` such that there are `m_- < 0 < m_+` with `X(m_-,0)` = `K` burgers, `X(1,m_+)` = `K` orders and `X(m_-,m_+) = ∅` is a.s. finite, with `E K < ∞`.
- Note: the name `K` clashes with the `K` of U4.
- Depends on: L3, L4, L6, L7. Outside: renewal theory / stationary distribution of a Markov chain (age processes `α_k, β_k`) and positive recurrence of the product chain. Mathlib has no Markov-chain ergodic theory.
- Not needed for T1. Difficulty: **INFRA-BLOCKED** (otherwise HARD).

### Section 3.4: monotonicity (lines 590-691)

**U7 embedded stacks** (definition, l.594-598)
- An embedded stack is a semi-infinite `{C,H}` stack with infinitely many of each type, together with a tip in `{(x,y) ∈ ℤ² : x+y even}`.
- `S ≤ S'` means the tips have equal height and the S-path is weakly left of the S'-path at every height. Difficulty: **EASY** (definition).

**L8 `l.monotonicity`** (Lemma, l.608)
- Statement: If `S_0 ≤ S̃_0` and both evolve under the same `X(1), X(2), …`, then `S_n ≤ S̃_n` for all `n`.
- Depends on: U7, P1 (one-step dynamics). Outside: none. Difficulty: **MEDIUM** (a careful case analysis over 5 symbols; induction).

**L9 `l.condexpbound`** (Lemma, l.614)
- Statement: For fixed `N` and `S_0`, `k ↦ E[D_N | X(j), j ≤ k]` is a martingale with increments `≤ 2`. The same holds when one additionally conditions on `(C_j)_{j≤N}`.
- Core deterministic claim: changing one `X(j)` changes `D_N` by at most 2 (**MEDIUM**, from L8).
- Depends on: L8. Outside: the Doob martingale, and "1-Lipschitz in each coordinate under a product measure ⇒ bounded martingale differences". The conditional-on-`C` version needs disintegration or a regular conditional law.
- Difficulty: **MEDIUM** (first part), **HARD** (second part).

**L10 `l.martingalebound`** (Lemma, l.653, Azuma-type)
- Statement: If `β_0 = 0` and the increments satisfy `|Δβ| ≤ 1`, then `P(max_{j≤n} n^{-1/2} β_j ≥ a) ≤ e^{-a+1/2}`.
- Depends on: none. Outside: Hoeffding's lemma (`cosh b ≤ e^{b²/2}` plus the convexity trick), and the supermartingale maximal inequality. Difficulty: **MEDIUM**.

**L11 `l.translateprob`** (Lemma, l.663)
- Statement: There are `C_1, C_2` such that for every `S_0`, every `a > 0` and every `n`, `P(max_{j≤n} |D_j| > a√n) ≤ C_1 e^{-C_2 a}`.
- Depends on: L9 (conditional version), L10, L8. Outside: conditioning on the `C` path, and the swap-plus-translate symmetry. Difficulty: **HARD**.

**L12a (deterministic part of `l.wordlength`, l.690)**
- Statement: Take an alternating `S_0`. If `|D_k|, |C_k| ≤ a√n/5` for `k ≤ n`, then no burger below depth `2a√n/5` is consumed, and `|X(1,i)| < a√n`.
- Depends on: U7, P1. Difficulty: **MEDIUM**.

**L12 `l.wordlength`** (Lemma, l.685)
- Statement: `P(sup_{i≤n} |X(1,i)| > a√n) ≤ C_1 e^{-C_2 a}`.
- Typo in the source: it prints `e^{-C_2 n}`. That is false for fixed `a` as `n → ∞`; it must be `e^{-C_2 a}`.
- Depends on: L11, L10, L12a. Difficulty: **MEDIUM** (given L11).

### Section 3.5: proof of L2 (lines 693-743)

**L13 `l.chinot2zerovariance`** (Lemma, l.697)
- Statement: If `χ ≠ 2` then `Var D_n = o(n)`.
- Depends on: L5, L6, L7, L12, L11, U3 (stationarity of `X(-∞,n)`).
- Outside: The proof sketch is informal: an "agree except top `a√n`" coupling. Convergence in probability plus uniform integrability gives `L²` convergence (in Mathlib).
- Difficulty: **HARD**. The proof needs to be rewritten rigorously first.

**L14 `l.zerovariancemeansmaximumdnsmall`** (Lemma, l.704)
- Statement: If `Var D_n = o(n)` then `n^{-1/2} max_{j<nt} |D_j| → 0` in probability for each `t`.
- Depends on: L11 (applied at the stopping/Markov times `kδn`, valid for every `S_0`). Outside: Chebyshev, a union bound, and the Markov property of the stack process. Difficulty: **MEDIUM-HARD**.

**L15 (implicit in the proof of T1, l.750)**
- Statement: `E|E| < ∞` implies `p ≥ 1/2`. Equivalently, `p < 1/2` implies `E|E| = ∞`, and then `#F` in `X(1,n)` is `o(√n)` in probability.
- Depends on: L7, L12, L1. Difficulty: **HARD**.

**L16 `l.distightness`** (Lemma, l.713)
- Statement: If `χ ≠ 2` and `Var D_n = o(n)`, then `E[|D(-n,-1)| 1_{J>n}] → 0`.
- Depends on: L14, V1-V3.
- Outside: The Doob h-transform measures `μ_n`, and the projective limit `μ_∞` (Kolmogorov extension). The scaling limit of SRW conditioned to stay positive to Bessel-3 (used only for tightness of `n^{-1/2} C`, see e.muncoudelta). A Radon–Nikodym comparison with the recentered walk (sketch only).
- Difficulty: **INFRA-BLOCKED**. The Bessel-3 step could possibly be replaced by elementary ballot or local estimates for the conditioned SRW. Even then it is **HARD+**.

### Section 4: random planar maps (lines 787-894)

**U8 planar maps, Q(M), dual M'** (definitions, l.139, 791)
- Statement: Rooted planar maps (graph plus sphere embedding up to homeomorphism), the quadrangulation `Q(M)` on `V ∪ F`, and the dual `M'`. The paper also claims `M ↔ Q(M)` is a bijection onto rooted bipartite quadrangulations (l.148).
- Outside: planar embedding topology. Not in Mathlib. A workaround is combinatorial maps (`σ, α` permutations on darts with genus 0 via Euler's formula). Difficulty: **INFRA-BLOCKED**, or **HARD** with combinatorial maps.

**U9 tree/dual tree** (l.808)
- Statement: If `T` is a spanning tree of `M`, then the duals of `E \ T` form a spanning tree `T'` of `M'`. `T ∪ T' ∪ Q` is a triangulation, and the peeling path crosses each `Q`-edge once.
- Depends on: U8. Outside: planar duality and the Jordan curve theorem, or Euler's formula on combinatorial maps. Difficulty: **INFRA-BLOCKED** (HARD combinatorially).

**U10a word side of Mullin** (l.810-812)
- Statement: For a word `W ∈ {C,H,c,h}*`, the following are equivalent: `W̄ = ∅`; the `{H,h}` projection and the `{C,c}` projection are both Dyck words; the associated lattice walk is an excursion in `ℤ²_{≥0}` from 0 to 0. Without `F`, `G` restricted to these letters is the product of two bicyclic monoids.
- Depends on: P1. Difficulty: **EASY**. This is a good early target.

**U10 Mullin bijection** (l.812)
- Statement: Rooted planar maps with `n` edges plus a spanning tree correspond bijectively to length-`2n` words `W` in `{C,H,c,h}` with `W̄ = ∅`, that is, to quadrant excursions.
- Further claims (l.814): quadrilaterals correspond to burgers, and the boundary of the explored region `U_k` corresponds to the stack.
- Depends on: U8, U9, U10a. Difficulty: **INFRA-BLOCKED** (planar maps). With combinatorial maps it is still **HARD+** (a multi-thousand-line project).

**U11 generalized bijection** (l.826-846)
- Statement: Rooted planar maps with `n` edges plus an *arbitrary* edge subset `T` correspond bijectively to length-`2n` words `W ∈ Θ*` with `W̄ = ∅`. This uses canonical loop-merging to `(T̃, T̃')` ("fictional edges") and replaces the corresponding orders by `F`.
- Further claim: each fictional order consumes the *top* burger.
- Depends on: U10, U2, P3. Difficulty: **INFRA-BLOCKED**. Equivalent to Bernardi; the proof in the paper is a sketch.

**U12 statistics table** (l.853-870)
- Statement: The following correspondences hold: `#edges(T̃) = #H` and `#edges(T̃') = #C`; `#loops = 1 + #F`; `#comp(T) = 1 + #(F matched to C)` and `#comp(T') = 1 + #(F matched to H)`; `#edges(T) = #(H–h) + #(C–F)` and `#edges(T') = #(C–c) + #(H–F)`.
- Depends on: U11. Difficulty: **INFRA-BLOCKED**. The word-side counting identities are EASY once U11 exists.

**U13 FK weight (e.pell, l.878-879)**
- Statement: Fix `p ∈ [0,1)`. Conditioned on `X(1..2n)` reducing to `∅`, a word with `ℓ` `F`-symbols has probability `∝ (2p/(1-p))^ℓ`. Also `p = √q/(2+√q)` iff `2p/(1-p) = √q`, for `q > 0`.
- Depends on: U10a (balanced counts: `n` burgers, `n` orders). Difficulty: **EASY** (finite product computation and field algebra). Through U11 this becomes an FK statement on maps, which is INFRA-BLOCKED.

**U14 subexponential return (e.logprobtozero, l.883-886)**
- Statement: `lim n^{-1} log μ{X(1,n) = ∅} = 0`, along even `n`.
- Depends on: T1 (and an L12-type argument). The cited proof uses T1. Outside: none beyond T1. Difficulty: **INFRA-BLOCKED** as written. An elementary proof may exist: a lower bound `≥ c^{√n}` from explicit constructions plus L12. That would be HARD.

**U15 infinite-volume limit (l.888-894)**
- Statement: Condition on `X(1,N) = ∅` and recenter at a uniform `k`. The local limit is `μ`, that is, `μ` is the infinite-volume FK map.
- Depends on: U14, U11. Outside: Cramér/Sanov on block empirical measures. Not in Mathlib. Difficulty: **INFRA-BLOCKED**.

---

## 2. Dependency graph (edges `A → B` mean "B uses A")

```
P1 → U1, U2, P3, V1, U10a, U4a, L8, L12a, U5
U1 → U2, P2, U3, V1
U2 → P2, P3, D1, V5, U11
P2 → U3, D1
P3 → U3, U11
U3 → L7, L13
D1 → (everything about C_n, D_n)
V1 → V2 → V3 → V4 → V5 → V6
V1,V2 → L5;  V1..V3 → L16
V4, V6, L2 → L1
L14, L16 → L2   (L13 is used through L14's hypothesis / L1 logic)
L13 → L2 (Var part)
L3, L4 → L6, P4
U4 → U5 → L5, L6, U6 → L6 → L7 → L13, L15, P4
U7 → L8 → L9 → L11 → L12, L14 ;  L10 → L11, L12 ;  L12a → L12
L12, L11, L5, L7 → L13 ;  L11 → L14 → L16, T1
L1, L7, L12 → L15 → T1 ;  L1, L14, L9, L13 → T1
U8 → U9 → U10 → U11 → U12 ;  U10a → U10, U13
T1 → U14 → U15 ;  U11 → U13(map form), U15
```

## 3. (a) Topological order

1. P1, U1, U10a, U13 (algebraic part), U2, U4a/b, U7, U6 (defs), e.deltahm
2. P3, V1, L8, L12a, D1 (definition, junk-valued off the null set)
3. L3 (Wald), L10 (Azuma), L4 (Foster–Lyapunov)
4. SRW infrastructure: gambler's ruin, recurrence, and `E K = ∞` (U4c)
5. P2 (with a shift 0-1 law), U3
6. V2, V3, V4
7. i.i.d.-blocks-at-stopping-times infrastructure, then U5 and U6 (i.i.d. parts)
8. V5, V6
9. L5, L6, L7
10. L9, L11, L12
11. L14, L13, L15
12. L16 (INFRA), L2, L1
13. T1 (INFRA), R1
14. P4 (INFRA: renewal and Markov chains)
15. U8, U9, U10, U11, U12 (INFRA: planar maps)
16. U14, U15 (INFRA)

## 4. (b) Proposed foundational Lean definitions

```lean
inductive Burger | C | H                        deriving DecidableEq, Fintype
inductive Sym | burger (b : Burger) | order (b : Burger) | flex  deriving DecidableEq, Fintype
-- Θ = Sym (5 elements)

/-- Reduced word: orders (left-to-right) then burgers (bottom-to-top). -/
structure Reduced where
  orders  : List (Option Burger)   -- none = flex F
  burgers : List Burger            -- last element = top of stack
deriving DecidableEq

/-- One-step action (paper's inductive construction, l.193). -/
def Reduced.step : Reduced → Sym → Reduced
  | ⟨o, s⟩, .burger b => ⟨o, s ++ [b]⟩
  | ⟨o, s⟩, .order b  => match removeLast? (· = b) s with
                         | some s' => ⟨o, s'⟩ | none => ⟨o ++ [some b], s⟩
  | ⟨o, s⟩, .flex     => match s.dropLast? with
                         | some s' => ⟨o, s'⟩ | none => ⟨o ++ [none], s⟩

def reduce (w : List Sym) : Reduced := w.foldl Reduced.step ⟨[], []⟩
def Reduced.toWord (r : Reduced) : List Sym := ...
def mul (r₁ r₂ : Reduced) : Reduced := r₂.toWord.foldl Reduced.step r₁   -- monoid structure

/-- The presented monoid, for P1. -/
def rels : List Sym → List Sym → Prop := ...   -- 6 generating relations
abbrev G := (conGen rels').Quotient            -- on FreeMonoid Sym
theorem reduce_respects : ∀ u v, rels u v → reduce u = reduce v      -- core of P1
def equivReduced : G ≃* Reduced                                       -- P1

/-- Count and discrepancy. -/
def cnt : Sym → ℤ ; def disc : Sym → ℤ   -- disc flex := 0 (only used on Y)

/-- Finite matching on a list (stack simulation tracking indices). -/
def matchFin (w : List Sym) : Fin w.length → Option (Fin w.length)
theorem matchFin_involutive ; theorem reduce_eq_unmatched   -- P3

/-- Infinite sequences. -/
abbrev Seq := ℤ → Sym
def window (X : Seq) (a b : ℤ) : Reduced := reduce ((List.range' ..).map X)  -- X(a,b)
def IsMatch (X : Seq) (m n : ℤ) : Prop :=
  m < n ∧ ∃ b, X m = .burger b ∧ n = least n' > m with no b in (window X m n').burgers
noncomputable def φ (X : Seq) (n : ℤ) : WithTop (WithBot ℤ)
def resolve (X : Seq) (n : ℤ) : Sym      -- Y(n); flex ↦ order (type of X (φ n)), junk if none
def Cwalk (X : Seq) : ℤ → ℤ ; def Dwalk (X : Seq) : ℤ → ℤ      -- C_n, D_n with C_0 = D_0 = 0

/-- Embedded stacks for Section 3.4 (index 0 = top). -/
structure EStack where
  stack : ℕ → Burger
  infC : ∀ N, ∃ k ≥ N, stack k = .C
  infH : ∀ N, ∃ k ≥ N, stack k = .H
  tip : ℤ × ℤ
def EStack.step : EStack → Sym → EStack
def EStack.le (S T : EStack) : Prop   -- same tip height ∧ pathX S k ≤ pathX T k ∀ k

/-- Probability. -/
def symLaw (p : ℝ≥0) (hp : p ≤ 1) : PMF Sym
noncomputable def μ (p) : Measure Seq := Measure.infinitePi (fun _ => (symLaw p).toMeasure)
def swapHC : Seq → Seq        -- measure-preserving involution (symmetry arguments)
def shift : Seq → Seq         -- measure-preserving (stationarity)
```

Design notes:
- Keep all deterministic lemmas (P1, U1, U2, P3, V1, L8, L12a, U10a, e.deltahm) on `List Sym` and `Seq` with no measure theory.
- Define `Y` and `φ` totally, with junk values, and prove `μ`-a.e. properties separately.
- Build one reusable lemma: "i.i.d. sequence restarted at an a.s.-finite stopping time is i.i.d. and independent of the pre-T σ-algebra". It is used by U5, U6, L5, L6, L7, V5 and P4.

## 5. (c) Honest estimate of what is realistically provable

**Realistic (high confidence).** Days to a couple of weeks of agent time.
- The full algebraic layer: P1 (the monoid of reduced words, with `G ≃* Reduced`), U1, U2, P3, V1, U10a, e.deltahm, and the word-side FK weight U13.
- L8 (monotonicity) and L12a.
- L3 (Wald) and L10 (Azuma-type bound), which are mostly standard probability with Mathlib martingales.
- In all, about 12-15 statements, mostly EASY or MEDIUM.

**Plausible with significant effort (Opus, weeks).**
- L4 (Foster–Lyapunov).
- SRW gambler's ruin and recurrence, and `J < ∞` a.s.
- V2-V4.
- The i.i.d.-blocks-at-stopping-times infrastructure, and with it U5, L5, L6.
- L9 (first part).
- P2, which needs a home-made 0-1 law for shift-invariant events.
- L7 via SLLN.
- L11, L12, and possibly L14.
- V5/V6, which are delicate because of the conditional symmetry at the stopping time `J`.

**Very hard or not realistic.**
- L13, whose proof needs rewriting first.
- L16 (Bessel-3, h-transform, Radon–Nikodym comparison).
- Hence L2, the full L1 (whose `p > 1/2` direction needs L2), and T1, which also needs Brownian motion, Donsker-type tightness and a Gaussian characterization.
- P4 (Markov-chain renewal).
- All of Section 4 beyond the word side (U8-U12, U14, U15), because Mathlib has no planar maps or Cramér/Sanov.

**Best "headline" targets that are achievable:**
- (i) P1, with `G` the 6-relation presented monoid.
- (ii) P3 together with U10a: the word-level Mullin correspondence (`W̄ = ∅` iff quadrant excursion).
- (iii) L8 together with the deterministic half of L9 (a one-symbol change moves `D_N` by at most 2).
- (iv) Conditional results such as: "V5 hypothesis ⇒ `Var D_n = (1-χp)n + o(n)`", and "χ = 2 ⇒ p ≤ 1/2" (e.p12), stated with the analytic hypotheses made explicit.
- (v) T1 stated with `sorry`, or with INFRA axioms clearly isolated: `BrownianMotion`, `Donsker` and `GaussianOfInfDiv` as explicit hypotheses.

Source issues to flag during formalization:
- l.687: `e^{-C_2 n}` should be `e^{-C_2 a}`.
- L4: the conditioning should be on `Z_1..Z_n`, not `Z_1..Z_k`; `δ^{k-1}` should be `(1-δ)^{k-1}`; and `β` should be `(b+c)/c`, not `(C+c)/c`.
- l.506: `R_0` should be `0`, not `-1`.
- l.507-508: index `j` is used for `m`.
- l.705: there is a stray `\rfloor`.
- P4 reuses the symbol `K`.
- L13 and L16 are proof sketches, not proofs.
