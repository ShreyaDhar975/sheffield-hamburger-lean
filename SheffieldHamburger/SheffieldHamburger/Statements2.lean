import SheffieldHamburger.Defs

/-!
# Statements for Sheffield, "Quantum gravity and inventory accumulation", part 2

This file states the paper claims that `Statements.lean` does not state. All proofs are `sorry`.
Line numbers refer to `source/hamburger.tex`. Labels (U3, U5, …) refer to `blueprint.md`.

Conventions (same as `Statements.lean`):
* `-- FAITHFULNESS NOTE:` (written inside docstrings as `FAITHFULNESS NOTE:`) marks every place
  where the Lean statement deviates from the literal text of the paper. This includes typo
  corrections, constant corrections, and reformulations.
* No axioms are used. All new definitions are total. Junk values are documented.
* No name here clashes with a name in `Statements.lean`, so both files can be imported together.

Section 4 (planar maps) uses *combinatorial maps*: a finite set of darts `D` with a permutation
`σ` (rotation around vertices) and a fixed-point-free involution `α` (the two darts of an edge).
Vertices are the cycles of `σ`, edges the cycles of `α`, faces the cycles of `σ ∘ α`. Genus 0 is
imposed by Euler's formula `V - E + F = 2`. This replaces "graph embedded in the sphere up to
orientation-preserving homeomorphism" (l.139, l.791). Rooted maps carry a root dart (an oriented
edge). Two rooted maps are identified when a dart bijection conjugates `σ` and `α` and maps root to
root (`CombMap.RIso`).

The orientation conventions used below (which way `σ` turns, which corner is the root corner)
were checked by brute force for `n ≤ 3` edges: the Mullin encoding is a bijection, the generalized
encoding is a bijection, `Q(M)` is a planar quadrangulation, and the corrected statistics table
(see `encodes_statistics`) holds, while the paper's literal table fails.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield

/-! ## Helpers -/

instance : MeasurableSpace Reduced := ⊤
instance : DiscreteMeasurableSpace Reduced := ⟨fun _ => trivial⟩
instance : MeasurableSpace Demand := ⊤
instance : DiscreteMeasurableSpace Demand := ⟨fun _ => trivial⟩

namespace Sym

/-- The burger type of a symbol. Junk value `C` for orders. -/
def burgerOf : Sym → Burger
  | burger b => b
  | _ => .C

/-- The order type of a symbol. Junk value `F` for burgers. -/
def demandOf : Sym → Demand
  | order b => .ord b
  | _ => .flex

end Sym

/-- The list of integers `a, a+1, …, b` (empty if `b < a`). -/
def idxRange (a b : ℤ) : List ℤ := (List.range (b - a + 1).toNat).map (fun i => a + i)

/-! ## U3: infinite stacks (l.295-309) -/

/-- The index set of `X(-∞,n)` (l.295): the `k ≤ n` with `φ(k) > n`. Here `φ(k) = +∞` (an
unmatched burger) counts as `> n`, and `φ(k) = -∞` (an unmatched order) does not. -/
def pastStack (X : Seq) (n : ℤ) : Set ℤ :=
  {k | k ≤ n ∧ ((phi X k = none ∧ (X k).isBurger = true) ∨ ∃ m, phi X k = some m ∧ n < m)}

/-- The index set of `X(n,∞)` (l.307): the `k ≥ n` with `φ(k) < n`. Here `φ(k) = -∞` (an
unmatched order) counts as `< n`. -/
def futureQueue (X : Seq) (n : ℤ) : Set ℤ :=
  {k | n ≤ k ∧ ((phi X k = none ∧ (X k).isBurger = false) ∨ ∃ m, phi X k = some m ∧ m < n)}

/-- `X(-∞,n)` as a semi-infinite stack read from the top (l.298): entry `i` is the burger at the
`i`-th largest element of `pastStack X n` (`i = 0` is the top). Junk if the set is finite. -/
def pastStackSeq (X : Seq) (n : ℤ) (i : ℕ) : Burger :=
  (X (n - Nat.nth (fun d : ℕ => n - (d : ℤ) ∈ pastStack X n) i)).burgerOf

/-- `X(n,∞)` as a semi-infinite queue read from the left (l.307): entry `i` is the order at the
`i`-th smallest element of `futureQueue X n`. Junk if the set is finite. -/
def futureQueueSeq (X : Seq) (n : ℤ) (i : ℕ) : Demand :=
  (X (n + Nat.nth (fun d : ℕ => n + (d : ℤ) ∈ futureQueue X n) i)).demandOf

open scoped Classical in
/-- **U3, part (a)** (l.309, deterministic). The burger stack of `X(m,n)` consists of the burgers
`X(k)`, `k ∈ [m,n] ∩ X(-∞,n)`, in order of appearance. So `X(-∞,n)` restricted to `[m,n]` is the
burger stack of `X(m,n)`. -/
theorem window_burgers_eq_pastStack (X : Seq) (m n : ℤ) :
    (window X m n).burgers =
      ((idxRange m n).filter (fun k => decide (k ∈ pastStack X n))).map (fun k => (X k).burgerOf) := by
  sorry

open scoped Classical in
/-- **U3, part (b)** (l.309, deterministic). The order stack of `X(m,n)` consists of the orders
`X(k)`, `k ∈ [m,n] ∩ X(m,∞)`, in order of appearance. -/
theorem window_orders_eq_futureQueue (X : Seq) (m n : ℤ) :
    (window X m n).orders =
      ((idxRange m n).filter (fun k => decide (k ∈ futureQueue X m))).map
        (fun k => (X k).demandOf) := by
  sorry

/-- **U3, part (c)** (l.309): the burger stack of `X(m,n)` only grows as `m` decreases, with new
burgers added on the left; the order stack of `X(n,m)` only grows as `m` increases, with new
orders added on the right. -/
theorem window_stacks_monotone (X : Seq) (m n : ℤ) :
    (window X m n).burgers <:+ (window X (m - 1) n).burgers ∧
      (window X n m).orders <+: (window X n (m + 1)).orders := by
  sorry

/-- **U3, part (d)** (l.298): `μ`-a.s., for every `n`, `X(-∞,n)` and `X(n,∞)` are infinite. -/
theorem infinite_stacks_ae (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ n : ℤ, (pastStack X n).Infinite ∧ (futureQueue X n).Infinite := by
  sorry

/-- **U3, part (e)** (l.309): `μ`-a.s., `X(-∞,n)` is the limit of the burger stacks of `X(m,n)` as
`m → -∞`: for each depth `i` (counted from the top), the `i`-th burger from the top of `X(m,n)` is
eventually the `i`-th element of `X(-∞,n)`. -/
theorem pastStack_limit (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (n : ℤ) (i : ℕ), ∀ᶠ m in atBot,
      (window X m n).burgers.reverse[i]? = some (pastStackSeq X n i) := by
  sorry

/-- **U3, part (f)** (l.309): `μ`-a.s., `X(n,∞)` is the limit of the order stacks of `X(n,m)` as
`m → ∞`. -/
theorem futureQueue_limit (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (n : ℤ) (i : ℕ), ∀ᶠ m in atTop,
      (window X n m).orders[i]? = some (futureQueueSeq X n i) := by
  sorry

/-! ## U5: the excursion decomposition (l.472-474) -/

/-- `R_m` (l.506): the least `j ≥ 1` with `𝒞(1,j) = -m`, the time of the `m`-th forward record
minimum of `𝒞`. `R_0 = 0`. Junk value `0` if there is no such `j` (a `μ`-null event).

FAITHFULNESS NOTE (typo correction): the paper sets `R_0 = -1`. The block formula
`X(R_{m-1}+1, R_m) = E_m V_m` at `m = 1` needs `R_0 = 0`, so we use `0`. -/
def Rtime (X : Seq) (m : ℕ) : ℤ :=
  if m = 0 then 0 else ((sInf {j : ℕ | 1 ≤ j ∧ cntW (segment X 1 j) = -(m : ℤ)} : ℕ) : ℤ)

/-- `L_m` (l.505): the least `j ≥ 0` with `𝒞(-j,0) = m`, so `-L_m` is the time of the `m`-th
backward record minimum. `L_0 = -1`. Junk value `0` if there is no such `j` (a `μ`-null event). -/
def Ltime (X : Seq) (m : ℕ) : ℤ :=
  if m = 0 then -1 else ((sInf {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)} : ℕ) : ℤ)

/-- `V_m` for `m ≥ 1` (l.472): the symbol at the `m`-th forward record minimum. -/
def Vright (X : Seq) (m : ℕ) : Sym := X (Rtime X m)

/-- `E_m` for `m ≥ 1` (l.474): the reduced form of the word strictly between `V_{m-1}` and `V_m`
(with `V_0` the point between `X(0)` and `X(1)`). -/
def Eright (X : Seq) (m : ℕ) : Reduced := window X (Rtime X (m - 1) + 1) (Rtime X m - 1)

/-- `V_{-m}` for `m ≥ 1` (l.472): the symbol at the `m`-th backward record minimum. -/
def Vleft (X : Seq) (m : ℕ) : Sym := X (-Ltime X m)

/-- `E_{-m}` for `m ≥ 1` (l.474): the reduced form of the word strictly between `V_{-m}` and
`V_{-m+1}`. -/
def Eleft (X : Seq) (m : ℕ) : Reduced := window X (-Ltime X m + 1) (-Ltime X (m - 1) - 1)

/-- The uniform law on `{C, H}`, the law of `V_i` for `i < 0` (l.474). -/
def burgerUnifLaw : Measure Sym :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (.burger .C) + (1 / 2 : ℝ≥0∞) • Measure.dirac (.burger .H)

/-- The law `((1-p)/2, (1-p)/2, p)` on `{h, c, F}`, the law of `V_i` for `i > 0` (l.474). -/
def recordOrderLaw (p : unitInterval) : Measure Sym :=
  ENNReal.ofReal ((1 - p) / 2) • Measure.dirac (.order .H) +
    ENNReal.ofReal ((1 - p) / 2) • Measure.dirac (.order .C) +
    ENNReal.ofReal p • Measure.dirac .flex

/-- The pair `(V_i, E_i)`, indexed by `i ∈ ℤ \ {0}` encoded as `ℕ ⊕ ℕ`: `inl m` is `i = -(m+1)`
and `inr m` is `i = m+1`. -/
def recordPair (X : Seq) : ℕ ⊕ ℕ → Sym × Reduced :=
  Sum.elim (fun m => (Vleft X (m + 1), Eleft X (m + 1))) (fun m => (Vright X (m + 1), Eright X (m + 1)))

/-- **U5, part (a)**: all record minima exist `μ`-a.s. (the walk `𝒞` is a simple random walk). -/
theorem record_times_finite_ae (p : unitInterval) (m : ℕ) :
    ∀ᵐ X ∂(mu p), (∃ j : ℕ, 1 ≤ j ∧ cntW (segment X 1 j) = -((m + 1 : ℕ) : ℤ)) ∧
      ∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = ((m + 1 : ℕ) : ℤ) := by
  sorry

/-- **U5, part (b)**: `E_1` is the excursion word `E` of l.463. -/
theorem Eright_one_eq_excursion (X : Seq)
    (h : ∃ j : ℕ, 1 ≤ j ∧ cntW (segment X 1 j) = -1) : Eright X 1 = excursion X := by
  sorry

/-- **U5, part (c)** (l.474). The pairs `(V_i, E_i)`, `i ≠ 0`, are independent. Within each pair,
`V_i` and `E_i` are independent. `V_i` is uniform on `{C,H}` for `i < 0`, and has law
`((1-p)/2, (1-p)/2, p)` on `{h, c, F}` for `i > 0`. Every `E_i` has the law of `E`.
Together these say: all `V_i` and `E_i` are mutually independent, the `E_i` are i.i.d. with the
law of `E` (in particular `E_1` and `E_{-1}` have the same law), and the `V_i` have the stated
laws. -/
theorem excursion_decomposition (p : unitInterval) :
    iIndepFun (fun (i : ℕ ⊕ ℕ) (X : Seq) => recordPair X i) (mu p) ∧
      (∀ m : ℕ, (mu p).map (fun X => recordPair X (.inl m)) =
        burgerUnifLaw.prod ((mu p).map excursion)) ∧
      (∀ m : ℕ, (mu p).map (fun X => recordPair X (.inr m)) =
        (recordOrderLaw p).prod ((mu p).map excursion)) := by
  sorry

/-! ## U6: the renewal sequences (l.499-509) -/

/-- The defining property of `O_m` (l.502): `X(-j,0)` has an empty order stack. -/
def Opred (X : Seq) (j : ℕ) : Prop := (window X (-(j : ℤ)) 0).orders = []

/-- The defining property of `B_m` (l.503): `j ≥ 1` and `X(1,j)` has an empty burger stack. -/
def Bpred (X : Seq) (j : ℕ) : Prop := 1 ≤ j ∧ (window X 1 j).burgers = []

/-- `j = L_{j'}` for some `j' ≥ 1`: `-j` is a backward record minimum. -/
def IsLeftRecord (X : Seq) (j : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ IsLeast {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)} j

/-- `j = R_{j'}` for some `j' ≥ 1`: `j` is a forward record minimum. -/
def IsRightRecord (X : Seq) (j : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ IsLeast {j : ℕ | 1 ≤ j ∧ cntW (segment X 1 j) = -(m : ℤ)} j

/-- The defining property of `L^H_m` (l.507): `X(-j,0)` has no hamburger orders and `j` is a
backward record minimum. -/
def LHpred (X : Seq) (j : ℕ) : Prop :=
  Demand.ord .H ∉ (window X (-(j : ℤ)) 0).orders ∧ IsLeftRecord X j

/-- The defining property of `R^H_m` (l.508): `j ≥ 1`, `X(1,j)` has no hamburgers and `j` is a
forward record minimum. -/
def RHpred (X : Seq) (j : ℕ) : Prop :=
  1 ≤ j ∧ Burger.H ∉ (window X 1 j).burgers ∧ IsRightRecord X j

/-- `O_m` (l.502), the `m`-th smallest `j ≥ 0` with `Opred`. `O_0 = -1`. Junk if fewer than `m`
such `j` exist. -/
def Otime (X : Seq) (m : ℕ) : ℤ := if m = 0 then -1 else (Nat.nth (Opred X) (m - 1) : ℤ)

/-- `B_m` (l.503), the `m`-th smallest `j ≥ 1` with `Bpred`. `B_0 = 0`. -/
def Btime (X : Seq) (m : ℕ) : ℤ := if m = 0 then 0 else (Nat.nth (Bpred X) (m - 1) : ℤ)

/-- `L^H_m` (l.507), the `m`-th smallest `j ≥ 0` with `LHpred`. `L^H_0 = -1`.

FAITHFULNESS NOTE (typo correction): the paper writes `X(-L^H_j, 0)` and `L^H_j = L_{j'}` inside
the definition of `L^H_m`. We read `j` as `m`. -/
def LHtime (X : Seq) (m : ℕ) : ℤ := if m = 0 then -1 else (Nat.nth (LHpred X) (m - 1) : ℤ)

/-- `R^H_m` (l.508), the `m`-th smallest `j ≥ 1` with `RHpred`. `R^H_0 = 0`.

FAITHFULNESS NOTE (typo correction): as for `LHtime`, the index `j` in `R^H_j = R_{j'}` is read
as `m`. -/
def RHtime (X : Seq) (m : ℕ) : ℤ := if m = 0 then 0 else (Nat.nth (RHpred X) (m - 1) : ℤ)

/-- The left block `X(-T_{m+1}, -T_m - 1)` of a left renewal sequence `T` (0-indexed). -/
def leftBlock (T : Seq → ℕ → ℤ) (X : Seq) (m : ℕ) : Reduced :=
  window X (-T X (m + 1)) (-T X m - 1)

/-- The right block `X(T_m + 1, T_{m+1})` of a right renewal sequence `T` (0-indexed). -/
def rightBlock (T : Seq → ℕ → ℤ) (X : Seq) (m : ℕ) : Reduced :=
  window X (T X m + 1) (T X (m + 1))

/-- **U6, part (a)** (l.505-506, deterministic): `X(-L_m, -L_{m-1}-1) = V_{-m} E_{-m}` and
`X(R_{m-1}+1, R_m) = E_m V_m` (as reduced words), when the record times exist. -/
theorem record_blocks_eq (X : Seq) (m : ℕ) (hm : 1 ≤ m) :
    ((∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)) →
        window X (-Ltime X m) (-Ltime X (m - 1) - 1) = reduce (Vleft X m :: (Eleft X m).toWord)) ∧
      ((∃ j : ℕ, 1 ≤ j ∧ cntW (segment X 1 j) = -(m : ℤ)) →
        window X (Rtime X (m - 1) + 1) (Rtime X m) = reduce ((Eright X m).toWord ++ [Vright X m])) := by
  sorry

/-- **U6, part (b)** (l.505-506): the blocks `X(-L_m, -L_{m-1}-1)` are i.i.d., and so are the blocks
`X(R_{m-1}+1, R_m)`. -/
theorem LR_blocks_iid (p : unitInterval) :
    (iIndepFun (fun m X => leftBlock Ltime X m) (mu p) ∧
        ∀ m, IdentDistrib (fun X => leftBlock Ltime X m) (fun X => leftBlock Ltime X 0)
          (mu p) (mu p)) ∧
      (iIndepFun (fun m X => rightBlock Rtime X m) (mu p) ∧
        ∀ m, IdentDistrib (fun X => rightBlock Rtime X m) (fun X => rightBlock Rtime X 0)
          (mu p) (mu p)) := by
  sorry

/-- **U6, part (c)** (l.502). If `O_1 < ∞` a.s., then a.s. there are infinitely many `O_m`, the
words `X(-O_m, -O_{m-1}-1)` are i.i.d., and each has an empty order stack. -/
theorem O_blocks_iid (p : unitInterval) (h : ∀ᵐ X ∂(mu p), ∃ j, Opred X j) :
    (∀ᵐ X ∂(mu p), {j | Opred X j}.Infinite) ∧
      iIndepFun (fun m X => leftBlock Otime X m) (mu p) ∧
      (∀ m, IdentDistrib (fun X => leftBlock Otime X m) (fun X => leftBlock Otime X 0)
        (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), ∀ m, (leftBlock Otime X m).orders = [] := by
  sorry

/-- **U6, part (d)** (l.503). If `B_1 < ∞` a.s., then a.s. there are infinitely many `B_m`, the
words `X(B_{m-1}+1, B_m)` are i.i.d., and each has an empty burger stack. -/
theorem B_blocks_iid (p : unitInterval) (h : ∀ᵐ X ∂(mu p), ∃ j, Bpred X j) :
    (∀ᵐ X ∂(mu p), {j | Bpred X j}.Infinite) ∧
      iIndepFun (fun m X => rightBlock Btime X m) (mu p) ∧
      (∀ m, IdentDistrib (fun X => rightBlock Btime X m) (fun X => rightBlock Btime X 0)
        (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), ∀ m, (rightBlock Btime X m).burgers = [] := by
  sorry

/-- **U6, part (e)** (l.507, and l.537). If `L^H_1 < ∞` a.s., then a.s. there are infinitely many
`L^H_m`, the words `X(-L^H_m, -L^H_{m-1}-1)` are i.i.d., each `L^H_m` is some `L_{j'}` (so each
block is a concatenation of blocks `X(-L_{j'}, -L_{j'-1}-1)`), and each block has no orders of
type `h` or `F` (l.537).

FAITHFULNESS NOTE: the paper does not say that the i.i.d. claim is conditional on `L^H_1 < ∞`. It
is meaningless otherwise, and the paper makes the same proviso for `O_m` and `B_m`. -/
theorem LH_blocks_iid (p : unitInterval) (h : ∀ᵐ X ∂(mu p), ∃ j, LHpred X j) :
    (∀ᵐ X ∂(mu p), {j | LHpred X j}.Infinite) ∧
      iIndepFun (fun m X => leftBlock LHtime X m) (mu p) ∧
      (∀ m, IdentDistrib (fun X => leftBlock LHtime X m) (fun X => leftBlock LHtime X 0)
        (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), ∀ m, (∃ m' : ℕ, 1 ≤ m' ∧ LHtime X (m + 1) = Ltime X m') ∧
        ∀ o ∈ (leftBlock LHtime X m).orders, o = .ord .C := by
  sorry

/-- **U6, part (f)** (l.508). If `R^H_1 < ∞` a.s., then a.s. there are infinitely many `R^H_m`, the
words `X(R^H_{m-1}+1, R^H_m)` are i.i.d., each `R^H_m` is some `R_{j'}`, and each block has no
burgers of type `H`.

FAITHFULNESS NOTE: as in `LH_blocks_iid`, the claim is made conditional on `R^H_1 < ∞`. The last
conjunct is the right-hand analogue of l.537, which the paper only invokes as "essentially the
same" (l.546). -/
theorem RH_blocks_iid (p : unitInterval) (h : ∀ᵐ X ∂(mu p), ∃ j, RHpred X j) :
    (∀ᵐ X ∂(mu p), {j | RHpred X j}.Infinite) ∧
      iIndepFun (fun m X => rightBlock RHtime X m) (mu p) ∧
      (∀ m, IdentDistrib (fun X => rightBlock RHtime X m) (fun X => rightBlock RHtime X 0)
        (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), ∀ m, (∃ m' : ℕ, 1 ≤ m' ∧ RHtime X (m + 1) = Rtime X m') ∧
        ∀ b ∈ (rightBlock RHtime X m).burgers, b = .C := by
  sorry

/-- At a backward record minimum, `X(-j,0)` has no `F` orders (used implicitly at l.526). -/
theorem no_flex_at_left_record (X : Seq) (j : ℕ) (h : IsLeftRecord X j) :
    Demand.flex ∉ (window X (-(j : ℤ)) 0).orders := by
  sorry

/-- **e.deltahm, general form** (l.526, deterministic). If `V̄` has no `F` orders, then the number
of `h` orders in `\overline{UV}` is `max(#h(V̄) - #H(Ū), 0) + #h(Ū)`. -/
theorem count_ordH_reduce_append (u v : List Sym) (hv : Demand.flex ∉ (reduce v).orders) :
    ((reduce (u ++ v)).orders.count (.ord .H) : ℤ) =
      max (((reduce v).orders.count (.ord .H) : ℤ) - (reduce u).burgers.count .H) 0 +
        (reduce u).orders.count (.ord .H) := by
  sorry

/-- **e.deltahm** (l.526): `H(m) = max{H(m-1) - h_m, 0} + o_m`, where `H(m)` is the number of
hamburger orders in `X(-L_m, 0)`, and `h_m`, `o_m` are the numbers of hamburgers and hamburger
orders in `X(-L_m, -L_{m-1}-1) = \overline{V_{-m} E_{-m}}`.

FAITHFULNESS NOTE: the paper states this for `m > 1`. It also holds at `m = 1` (with
`H(0) = 0`), and we state it for all `m ≥ 1` on the event that `L_m` exists. -/
theorem deltahm (X : Seq) (m : ℕ) (hm : 1 ≤ m)
    (hL : ∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)) :
    ((window X (-Ltime X m) 0).orders.count (.ord .H) : ℤ) =
      max (((window X (-Ltime X (m - 1)) 0).orders.count (.ord .H) : ℤ) -
          (leftBlock Ltime X (m - 1)).burgers.count .H) 0 +
        (leftBlock Ltime X (m - 1)).orders.count (.ord .H) := by
  sorry

/-! ## L6: five equivalent finiteness conditions (l.512) -/

/-- **L6** (`l.finiteexpectationequivalence`, l.512). The following are equivalent:
1. `E|E| < ∞`;
2. `E|X(-L^H_1, 0)| < ∞`;
3. `E|X(1, R^H_1)| < ∞`;
4. `O_1 < ∞` a.s. and `E|X(-O_1, 0)| < ∞`;
5. `B_1 < ∞` a.s. and `E|X(1, B_1)| < ∞`.

FAITHFULNESS NOTE: in items 2 and 3 the paper leaves implicit that `L^H_1` and `R^H_1` are a.s.
finite (otherwise the word is infinite and has infinite length). Our times have junk value `0`
when they do not exist, so we state that finiteness explicitly, as items 4 and 5 do. -/
theorem finiteexpectationequivalence (p : unitInterval) :
    List.TFAE
      [∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞,
       (∀ᵐ X ∂(mu p), ∃ j, LHpred X j) ∧
         ∫⁻ X, ((window X (-LHtime X 1) 0).length : ℝ≥0∞) ∂(mu p) < ∞,
       (∀ᵐ X ∂(mu p), ∃ j, RHpred X j) ∧
         ∫⁻ X, ((window X 1 (RHtime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞,
       (∀ᵐ X ∂(mu p), ∃ j, Opred X j) ∧
         ∫⁻ X, ((window X (-Otime X 1) 0).length : ℝ≥0∞) ∂(mu p) < ∞,
       (∀ᵐ X ∂(mu p), ∃ j, Bpred X j) ∧
         ∫⁻ X, ((window X 1 (Btime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞] := by
  sorry

/-! ## L7: stack fractions (l.551) -/

/-- Fraction of hamburgers among the top `n` burgers of `X(-∞,0)`. -/
def pastFracH (X : Seq) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun i => pastStackSeq X 0 i = .H)).card : ℝ) / n

/-- Fraction of orders of type `o` among the leftmost `n` orders of `X(1,∞)`. -/
def queueFrac (X : Seq) (o : Demand) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun i => futureQueueSeq X 1 i = o)).card : ℝ) / n

/-- **L7** (`l.stackfraction`, l.551). If `E|E| < ∞`, then a.s. the fraction of `H` among the top
`n` elements of `X(-∞,0)` tends to `1/2`. Also, the fractions of `c`, `h`, `F` among the leftmost
`n` elements of `X(1,∞)` tend a.s. to deterministic constants `a`, `b`, `f` with `a = b`. These
are all positive if `p < 1`. If `p = 1` there are only `F` symbols, so `a = b = 0` and `f = 1`.
If `E|E| = ∞`, then a.s. the fraction of `F` among the leftmost `n` elements of `X(1,∞)` tends to
`0`. -/
theorem stackfraction (p : unitInterval) :
    (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ →
      (∀ᵐ X ∂(mu p), Tendsto (pastFracH X) atTop (𝓝 (1 / 2))) ∧
      ∃ a b f : ℝ, a = b ∧
        (∀ᵐ X ∂(mu p), Tendsto (queueFrac X (.ord .C)) atTop (𝓝 a) ∧
          Tendsto (queueFrac X (.ord .H)) atTop (𝓝 b) ∧
          Tendsto (queueFrac X .flex) atTop (𝓝 f)) ∧
        ((p : ℝ) < 1 → 0 < a ∧ 0 < b ∧ 0 < f) ∧
        ((p : ℝ) = 1 → a = 0 ∧ b = 0 ∧ f = 1)) ∧
    (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) = ∞ →
      ∀ᵐ X ∂(mu p), Tendsto (queueFrac X .flex) atTop (𝓝 0)) := by
  sorry

/-! ## P4: bottlenecks (l.564) -/

/-- The set of positive `K` for which there are `mlo < 0 < mhi` such that `X(mlo,0)` has no orders
and `K` burgers, `X(1,mhi)` has no burgers and `K` orders, and `X(mlo,mhi) = ∅` (l.565-569). -/
def bottleneckSet (X : Seq) : Set ℕ :=
  {K | 0 < K ∧ ∃ mlo mhi : ℤ, mlo < 0 ∧ 0 < mhi ∧
    (window X mlo 0).orders = [] ∧ (window X mlo 0).burgers.length = K ∧
    (window X 1 mhi).burgers = [] ∧ (window X 1 mhi).orders.length = K ∧
    window X mlo mhi = Reduced.empty}

/-- The bottleneck size `K` of P4: the infimum of `bottleneckSet`. Junk value `0` if the set is
empty. (This `K` is unrelated to `Ktime`.) -/
def bottleneck (X : Seq) : ℕ := sInf (bottleneckSet X)

/-- **P4** (`p.bottleneck`, l.564). If `E|E| < ∞`, then `K` is a.s. finite and `E[K] < ∞`. -/
theorem bottleneck_finite (p : unitInterval)
    (h : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), (bottleneckSet X).Nonempty) ∧
      ∫⁻ X, (bottleneck X : ℝ≥0∞) ∂(mu p) < ∞ := by
  sorry

/-! ## R1: the generalization remark (l.757) -/

/-- `A_n = (𝒟_n - 𝒟_0, 𝒞_n - 𝒞_0)` for the dynamics started from `S₀` and driven by
`X(1), X(2), …`, for `n ≥ 0`. Value `0` for `n < 0`. -/
def AfromInt (S₀ : EStack) (X : Seq) (n : ℤ) : ℝ × ℝ :=
  if 0 ≤ n then
    (((S₀.Dfrom X n.toNat - S₀.tip.1 : ℤ) : ℝ), ((S₀.Cfrom X n.toNat - S₀.tip.2 : ℤ) : ℝ))
  else 0

/-- The rescaled path `t ↦ ε A_{t/ε²}` on `[0, T]` for the dynamics started from `S₀`. For
`t ≥ 0`, `interpSum` is the piecewise linear interpolation (its negative-time part vanishes). -/
def rescaledPathFrom (S₀ : EStack) (X : Seq) (ε T : ℝ) : C(Set.Icc 0 T, ℝ × ℝ) where
  toFun t := ε • interpSum (AfromInt S₀ X) (⌈T / ε ^ 2⌉₊ + 1) ((t : ℝ) / ε ^ 2)
  continuous_toFun := by
    have := continuous_interpSum (AfromInt S₀ X) (⌈T / ε ^ 2⌉₊ + 1)
    fun_prop

open scoped Classical in
/-- The one-sided limit path `t ↦ (B¹_{αt}, B²_t)` on `[0, T]`. Junk value `0` when the path is
not continuous (a null event). -/
def bmLimitPathPos {Ω' : Type*} (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω') :
    C(Set.Icc 0 T, ℝ × ℝ) :=
  let g : Set.Icc 0 T → ℝ × ℝ := fun t =>
    (B 0 (Real.toNNReal (α * t)) ω, B 1 (Real.toNNReal t) ω)
  if h : Continuous g then ⟨g, h⟩ else 0

/-- A stack is *well balanced* (l.758) if the fraction of hamburgers among its top `k` elements
tends to `1/2`. -/
def EStack.WellBalanced (S : EStack) : Prop :=
  Tendsto (fun k : ℕ => (((Finset.range k).filter (fun i => S.stack i = .H)).card : ℝ) / k)
    atTop (𝓝 (1 / 2))

/-- **R1** (`r.generalization`, l.757). When `p ≤ 1/2`, the conclusion of T1 holds on `[0, ∞)`
with an arbitrary time-zero stack `S₀` in place of `X(-∞,0)`. When `p > 1/2` it holds for every
well-balanced `S₀`. As in `brownianlimit`, we fix a compact interval `[0, T]`, quantify over all
bounded continuous test functions, and use any realization of two independent standard Brownian
motions.

FAITHFULNESS NOTE: the paper gives no proof (it is a remark). "Arbitrary stack" is read as an
arbitrary *valid* embedded stack (`EStack.Valid`: infinitely many burgers of each type), since
otherwise the dynamics is undefined (an order may find no burger). We normalize `A_0 = 0` by
subtracting the tip of `S₀`. -/
theorem generalization (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    let conclusion : EStack → Prop := fun S₀ =>
      ∀ F : BoundedContinuousFunction C(Set.Icc 0 T, ℝ × ℝ) ℝ,
        (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPathFrom S₀ X ε T)) (mu p)) ∧
        Tendsto (fun ε => ∫ X, F (rescaledPathFrom S₀ X ε T) ∂(mu p)) (𝓝[>] 0)
          (𝓝 (∫ ω, F (bmLimitPathPos B (alpha p) T ω) ∂P'))
    ((p : ℝ) ≤ 1 / 2 → ∀ S₀ : EStack, S₀.Valid → conclusion S₀) ∧
      (1 / 2 < (p : ℝ) → ∀ S₀ : EStack, S₀.Valid → S₀.WellBalanced → conclusion S₀) := by
  sorry

/-! ## Section 4.1: combinatorial planar maps (l.139, l.791-808) -/

/-- A combinatorial map on the dart set `D`: `σ` is the rotation of darts around their vertex and
`α` exchanges the two darts (orientations) of an edge. The validity conditions are in
`CombMap.IsPlanar`. -/
structure CombMap (D : Type*) where
  /-- Rotation around vertices. -/
  σ : Equiv.Perm D
  /-- Edge involution. -/
  α : Equiv.Perm D

namespace CombMap

variable {D : Type*} (M : CombMap D)

/-- Number of vertices: the number of cycles of `σ`. -/
def numVertices : ℕ := Nat.card (Quot fun d d' : D => M.σ d = d')

/-- Number of faces: the number of cycles of the face permutation `σ ∘ α`. -/
def numFaces : ℕ := Nat.card (Quot fun d d' : D => M.σ (M.α d) = d')

/-- Number of edges: the number of cycles of `α` (half the number of darts, for a planar map). -/
def numEdges : ℕ := Nat.card (Quot fun d d' : D => M.α d = d')

/-- Connectivity: `⟨σ, α⟩` acts transitively on darts (and there is at least one dart). -/
def IsConnected : Prop := Nat.card (Quot fun d d' : D => M.σ d = d' ∨ M.α d = d') = 1

/-- A planar map with at least one edge (l.791): `α` is a fixed-point-free involution, the map is
connected, and it has genus `0`, i.e. Euler's formula `V - E + F = 2` holds. -/
def IsPlanar [Fintype D] : Prop :=
  (∀ d, M.α d ≠ d) ∧ (∀ d, M.α (M.α d) = d) ∧ M.IsConnected ∧
    (M.numVertices : ℤ) - M.numEdges + M.numFaces = 2

/-- The dual map `M'` (l.791): vertices of `M'` are faces of `M`. The dart of `M'` crossing an
edge `e` of `M` is identified with the dart of `e`. -/
def dual : CombMap D := ⟨M.σ * M.α, M.α⟩

/-- The quadrangulation `Q(M)` (l.791). Its darts are `D ⊕ D`. The `Q`-edge `{inl d, inr d}` joins
the vertex of `d` to the face containing the corner between `d` and `σ d`. Around a vertex of `M`,
`Q`-darts turn like `σ`. Around a face vertex, they turn like `σ⁻¹ ∘ α`. -/
def quad : CombMap (D ⊕ D) := ⟨Equiv.sumCongr M.σ (M.σ⁻¹ * M.α), Equiv.sumComm D D⟩

/-- Two rooted maps with distinguished dart sets are isomorphic: some dart bijection conjugates
`σ` and `α`, sends root to root, and sends one dart set onto the other. -/
def RIso {D D' : Type*} (M : CombMap D) (r : D) (T : Set D) (M' : CombMap D') (r' : D')
    (T' : Set D') : Prop :=
  ∃ e : D ≃ D', (∀ d, e (M.σ d) = M'.σ (e d)) ∧ (∀ d, e (M.α d) = M'.α (e d)) ∧ e r = r' ∧
    ∀ d, d ∈ T ↔ e d ∈ T'

variable [Fintype D] [DecidableEq D]

/-- An edge subset of `M`, as an `α`-closed set of darts. -/
def EdgeClosed (T : Finset D) : Prop := ∀ d ∈ T, M.α d ∈ T

/-- The number of connected components of the spanning subgraph `(V, T)`: orbits of the darts
under "rotate around a vertex" and "cross an edge of `T`". -/
def numComponents (T : Finset D) : ℕ :=
  Nat.card (Quot fun d d' : D => M.σ d = d' ∨ (d ∈ T ∧ M.α d = d'))

/-- `T` is a spanning tree of `M`: it is an edge subset, `(V, T)` is connected, and
`#edges(T) = #V - 1`. -/
def IsSpanningTree (T : Finset D) : Prop :=
  M.EdgeClosed T ∧ M.numComponents T = 1 ∧ T.card / 2 + 1 = M.numVertices

/-- The tour (exploration path) for the edge set `T` (l.808, l.826): from dart `d`, cross the edge
if it is in `T`, then rotate. Its cycles are the loops of Figure `planarmapfigsloops`. Each dart
corresponds to one corner, i.e. one `Q`-edge. -/
def tour (T : Finset D) (d : D) : D := M.σ (if d ∈ T then M.α d else d)

/-- The number of loops of `(M, T)` (l.826): the number of cycles of the tour. -/
def numLoops (T : Finset D) : ℕ := Nat.card (Quot fun d d' : D => M.tour T d = d')

/-- The Mullin word of a rooted map with spanning tree (l.810). Follow the tour from the root for
`|D| = 2n` steps. At a dart of `T` write `H` if its edge is visited for the first time and `h`
otherwise. At a dart not in `T` write `C` the first time and `c` the second time.

FAITHFULNESS NOTE: the paper defines the word through the lattice walk
`d(e_i) = (tree distance to the root, dual-tree distance to the dual root)`. The two descriptions
agree: the first coordinate goes up exactly at first visits of tree edges, and the second exactly
at first crossings of dual-tree edges. The paper's rooting convention (the `Q`-edge next clockwise
from the root edge, l.808) and its clockwise/counterclockwise conventions may differ from ours by a
reflection. This does not affect any of the bijection or counting statements. -/
def mullinWord (r : D) (T : Finset D) : List Sym :=
  (List.range (Fintype.card D)).map fun i =>
    let d := (M.tour T)^[i] r
    let first : Bool := decide (M.α d ∉ (List.range i).map (fun j => (M.tour T)^[j] r))
    if d ∈ T then (if first then .burger .H else .order .H)
    else (if first then .burger .C else .order .C)

end CombMap

/-- Resolve the `F` symbols of a finite word (the finite analogue of `Y`, l.317): each `F` is
replaced by `c` or `h` according to the type of the burger it consumes. Unmatched `F`s stay. -/
def resolveWord (w : List Sym) : List Sym :=
  w.zipIdx.map fun q =>
    match q.1 with
    | .flex =>
      match (matchRun w).pairs.find? (fun pr => pr.2 == q.2) with
      | some (i, _) =>
        match w[i]? with
        | some (.burger b) => .order b
        | _ => .flex
      | none => .flex
    | s => s

/-- The number of matches, within the finite word `w`, of a burger `s` with an order `t`. -/
def matchCount (w : List Sym) (s t : Sym) : ℕ :=
  ((matchRun w).pairs.filter (fun pr => w[pr.1]? == some s && w[pr.2]? == some t)).length

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

/-- The dart `d` lies on an edge that is visited (by the tour of `Tt` from `r`) at a position `j`
where `w` has an `F`. These are the "fictional" edges of l.834. -/
def flippedAt (r : D) (Tt : Finset D) (w : List Sym) (d : D) : Prop :=
  ∃ j < w.length, w[j]? = some .flex ∧ (d = (M.tour Tt)^[j] r ∨ d = M.α ((M.tour Tt)^[j] r))

/-- The word `w` encodes the rooted map `(M, r)` with the edge set `T`, via the spanning tree `Tt`
(l.843-846): `w̄ = ∅`, the Mullin word of `Tt` is `w` with each `F` resolved to the order it
fills, and `T` is obtained from `Tt` by switching every edge of a quadrilateral whose order
symbol is an `F`. -/
def EncodesVia (r : D) (T Tt : Finset D) (w : List Sym) : Prop :=
  reduce w = Reduced.empty ∧ M.IsSpanningTree Tt ∧ M.mullinWord r Tt = resolveWord w ∧
    ∀ d, d ∈ T ↔ ¬ (d ∈ Tt ↔ M.flippedAt r Tt w d)

/-- The word `w` encodes `(M, r, T)` (U11). This is the graph of the decoding map of l.846: replace
each `F` by the order it fills, decode the Mullin word to `(M, Tt)`, and switch the edges at the
`F` positions. -/
def Encodes (r : D) (T : Finset D) (w : List Sym) : Prop := ∃ Tt, M.EncodesVia r T Tt w

end CombMap

open CombMap

/-! ## U8: the quadrangulation `Q(M)` (l.148, l.791) -/

/-- **U8, part (a)** (l.791). For a planar map `M` with `n` edges, `Q(M)` is a planar map whose
faces are all quadrilaterals, with exactly `n` faces (one per edge of `M`) and `V + F` vertices.
It is bipartite: every `Q`-edge joins a vertex of `M` (`inl` side) to a face of `M` (`inr` side). -/
theorem quad_isPlanar {D : Type*} [Fintype D] (M : CombMap D) (hM : M.IsPlanar) :
    M.quad.IsPlanar ∧
      (∀ x, Function.minimalPeriod (fun y => M.quad.σ (M.quad.α y)) x = 4) ∧
      M.quad.numFaces = M.numEdges ∧
      M.quad.numVertices = M.numVertices + M.numFaces ∧
      ∀ x, (M.quad.σ x).isLeft = x.isLeft ∧ (M.quad.α x).isLeft = !x.isLeft := by
  sorry

/-- **U8, part (b)** (l.148): `M ↦ Q(M)` is injective on rooted planar maps up to isomorphism. The
root of `Q(M)` is the `Q`-dart at the root vertex in the root corner. -/
theorem quad_injective {D D' : Type*} [Fintype D] [Fintype D'] (M : CombMap D) (M' : CombMap D')
    (hM : M.IsPlanar) (hM' : M'.IsPlanar) (r : D) (r' : D')
    (h : CombMap.RIso M.quad (.inl r) ∅ M'.quad (.inl r') ∅) : CombMap.RIso M r ∅ M' r' ∅ := by
  sorry

/-- **U8, part (c)** (l.148): every rooted bipartite planar quadrangulation is `Q(M)` for some
rooted planar map `M` (with half as many darts). The root vertex of the quadrangulation becomes a
vertex of `M`. -/
theorem quad_surjective {D' : Type*} [Fintype D'] (Q : CombMap D') (hQ : Q.IsPlanar)
    (h4 : ∀ x, Function.minimalPeriod (fun y => Q.σ (Q.α y)) x = 4)
    (hbip : ∃ c : D' → Bool, (∀ x, c (Q.σ x) = c x) ∧ ∀ x, c (Q.α x) ≠ c x) (r' : D') :
    ∃ (M : CombMap (Fin (Fintype.card D' / 2))) (r : Fin (Fintype.card D' / 2)),
      M.IsPlanar ∧ CombMap.RIso M.quad (.inl r) ∅ Q r' ∅ := by
  sorry

/-! ## U9: tree and dual tree (l.808) -/

/-- **U9, part (a)**: the dual of a planar map is planar. -/
theorem dual_isPlanar {D : Type*} [Fintype D] (M : CombMap D) (hM : M.IsPlanar) :
    M.dual.IsPlanar := by
  sorry

/-- **U9, part (b)** (l.808): if `T` is a spanning tree of `M`, then the duals of the edges not in
`T` form a spanning tree `T'` of `M'`. -/
theorem dual_spanningTree {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) :
    M.dual.IsSpanningTree (Finset.univ \ T) := by
  sorry

/-- **U9, part (c)** (l.808): the path determined by `T` and `T'` crosses each edge of `Q` (i.e.
visits each dart) exactly once before returning to its start.

FAITHFULNESS NOTE: the paper also says that `T ∪ T' ∪ Q` is a triangulation with each triangle
containing two `Q`-edges. We do not construct this triangulation. Its content that matters
(the path passes through each triangle once, so through each `Q`-edge once) is this statement. -/
theorem tour_single_cycle {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) :
    (M.tour T)^[Fintype.card D] r = r ∧ ∀ d, ∃ i < Fintype.card D, (M.tour T)^[i] r = d := by
  sorry

/-! ## U10: the Mullin bijection (l.810-814) -/

/-- **U10, part (a)** (l.810-812): the Mullin word of a tree-rooted planar map with `n` edges is a
word of length `2n` in `{C, H, c, h}` with `W̄ = ∅`. -/
theorem mullinWord_spec {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.IsSpanningTree T) :
    (M.mullinWord r T).length = 2 * M.numEdges ∧ Sym.flex ∉ M.mullinWord r T ∧
      reduce (M.mullinWord r T) = Reduced.empty := by
  sorry

/-- **U10, part (b)** (l.812): the Mullin word determines the tree-rooted map up to isomorphism. -/
theorem mullinWord_injective {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (M : CombMap D) (M' : CombMap D') (hM : M.IsPlanar) (hM' : M'.IsPlanar)
    (r : D) (r' : D') (T : Finset D) (T' : Finset D') (hT : M.IsSpanningTree T)
    (hT' : M'.IsSpanningTree T') (h : M.mullinWord r T = M'.mullinWord r' T') :
    CombMap.RIso M r T M' r' T' := by
  sorry

/-- **U10, part (c)** (l.812): every word of length `2n ≥ 2` in `{C, H, c, h}` with `W̄ = ∅` is the
Mullin word of a tree-rooted planar map with `n` edges.

FAITHFULNESS NOTE: combinatorial maps cannot represent the map with one vertex and no edges, so we
take `n ≥ 1`. The case `n = 0` (that map and the empty word) is trivial. -/
theorem mullinWord_surjective (n : ℕ) (hn : 1 ≤ n) (w : List Sym) (hlen : w.length = 2 * n)
    (hF : Sym.flex ∉ w) (hred : reduce w = Reduced.empty) :
    ∃ (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (T : Finset (Fin (2 * n))),
      M.IsPlanar ∧ M.IsSpanningTree T ∧ M.mullinWord r T = w := by
  sorry

/-- **U10, part (d)** (l.814): each quadrilateral of `Q` (i.e. each edge of `M`) is one burger. The
burger is added when the tour first visits the edge and ordered when it visits it the second time:
positions `i < j` are matched in the word iff the darts visited at times `i` and `j` are the two
darts of one edge. -/
theorem mullinWord_match_iff {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.IsSpanningTree T) (i j : ℕ)
    (hj : j < Fintype.card D) :
    FinMatch (M.mullinWord r T) i j ↔ i < j ∧ (M.tour T)^[j] r = M.α ((M.tour T)^[i] r) := by
  sorry

/-! ## U11: the generalized bijection (l.826-846) -/

/-- **U11, part (a)** (l.846): every rooted planar map with an arbitrary edge subset `T` is encoded
by exactly one word. -/
theorem encodes_existsUnique {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.EdgeClosed T) :
    ∃! w : List Sym, M.Encodes r T w := by
  sorry

/-- **U11, part (b)** (l.846): every word of length `2n ≥ 2` in `Θ` with `W̄ = ∅` encodes some
rooted planar map with `n` edges and some edge subset.

FAITHFULNESS NOTE: `n ≥ 1`, as in `mullinWord_surjective`. -/
theorem encodes_surjective (n : ℕ) (hn : 1 ≤ n) (w : List Sym) (hlen : w.length = 2 * n)
    (hred : reduce w = Reduced.empty) :
    ∃ (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (T : Finset (Fin (2 * n))),
      M.IsPlanar ∧ M.EdgeClosed T ∧ M.Encodes r T w := by
  sorry

/-- **U11, part (c)** (l.846): a word determines the rooted map with edge subset up to
isomorphism. With parts (a) and (b), this says `Encodes` is a bijection between isomorphism
classes of rooted planar maps with `n` edges and an edge subset, and words of length `2n` in `Θ`
with `W̄ = ∅`. -/
theorem encodes_injective {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (M : CombMap D) (M' : CombMap D') (hM : M.IsPlanar) (hM' : M'.IsPlanar)
    (r : D) (r' : D') (T : Finset D) (T' : Finset D') (hT : M.EdgeClosed T)
    (hT' : M'.EdgeClosed T') (w : List Sym) (h : M.Encodes r T w) (h' : M'.Encodes r' T' w) :
    CombMap.RIso M r T M' r' T' := by
  sorry

/-- **U11, part (d)** (l.843): if `T` is a spanning tree, its word is its Mullin word (no `F`).
So U11 extends U10. -/
theorem encodes_spanningTree {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.IsSpanningTree T) :
    M.Encodes r T (M.mullinWord r T) := by
  sorry

/-! ## U12: the statistics table (l.853-870) -/

/-- **U12** (table, l.853-870). Let `w` encode `(M, r, T)` via the spanning tree `Tt`, and let
`T' = (complement of T)` in the dual map. Then:
* `#edges(Tt) = #H` and `#edges(Tt') = #C`;
* `#loops = 1 + #F`;
* `#components(T) = 1 + #(F matched to H)` and `#components(T') = 1 + #(F matched to C)`;
* `#edges(T) = #(H–h matches) + #(C–F matches)` and `#edges(T') = #(C–c) + #(H–F)`.

FAITHFULNESS NOTE (correction): the paper's table says `#components(T) = 1 + #(F matched to C)`
and `#components(T') = 1 + #(F matched to H)`. Those two rows are swapped. The paper's rows for
`#edges(T)` and `#edges(T')` (which we keep) give `|T| = V - 1 - #(H–F) + #(C–F)`. Euler's
formula for the planar subgraph `T` gives `#comp(T) = V - |T| + #comp(T') - 1`. Hence
`#comp(T) - #comp(T') = #(H–F) - #(C–F)`, which contradicts the paper's rows unless
`#(H–F) = #(C–F)`. Example: the one-edge map with `T = ∅` has word `HF` and two components. The
corrected table was verified by brute force for all maps with at most 3 edges. -/
theorem encodes_statistics {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T Tt : Finset D) (hT : M.EdgeClosed T) (w : List Sym)
    (h : M.EncodesVia r T Tt w) :
    Tt.card / 2 = w.count (.burger .H) ∧
    (Finset.univ \ Tt).card / 2 = w.count (.burger .C) ∧
    M.numLoops T = 1 + w.count .flex ∧
    M.numComponents T = 1 + matchCount w (.burger .H) .flex ∧
    M.dual.numComponents (Finset.univ \ T) = 1 + matchCount w (.burger .C) .flex ∧
    T.card / 2 = matchCount w (.burger .H) (.order .H) + matchCount w (.burger .C) .flex ∧
    (Finset.univ \ T).card / 2 =
      matchCount w (.burger .C) (.order .C) + matchCount w (.burger .H) .flex := by
  sorry

/-! ## U13: the FK weight (l.876-881) -/

/-- **U13, part (a)** (from e.pell, l.878): a word `w` of length `2n` with `w̄ = ∅` and `ℓ` symbols
`F` has `μ`-probability `(1/4)^n ((1-p)/4)^{n-ℓ} (p/2)^ℓ` (it has `n` burgers and `n` orders). -/
theorem prob_segment_eq (p : unitInterval) (n : ℕ) (w : List Sym) (hlen : w.length = 2 * n)
    (hred : reduce w = Reduced.empty) :
    mu p {X | segment X 1 (2 * n) = w} =
      ENNReal.ofReal ((1 / 4) ^ n * ((1 - p) / 4) ^ (n - w.count .flex) *
        (p / 2) ^ w.count .flex) := by
  sorry

/-- **U13, part (b)** (e.pell, l.878). Fix `p ∈ [0,1)` and `n`. Conditioned on `X(1)…X(2n)` reducing
to `∅`, a word with `ℓ` symbols `F` has probability proportional to `(2p/(1-p))^ℓ`. -/
theorem fk_weight_word (p : unitInterval) (hp : (p : ℝ) < 1) (n : ℕ) :
    ∃ c : ℝ≥0∞, ∀ w : List Sym, w.length = 2 * n → reduce w = Reduced.empty →
      ProbabilityTheory.cond (mu p) {X | reduce (segment X 1 (2 * n)) = Reduced.empty}
          {X | segment X 1 (2 * n) = w} =
        c * ENNReal.ofReal (2 * p / (1 - p)) ^ w.count .flex := by
  sorry

/-- **U13, part (c)** (e.pell, l.878, map form). Fix `p ∈ [0,1)` and `n ≥ 1`. Under the bijection of
U11, the conditional law of the rooted map with edge subset encoded by `X(1)…X(2n)`, given
`X(1,2n) = ∅`, gives `(M, T)` probability proportional to `(2p/(1-p))^{#F} = (2p/(1-p))^{ℓ - 1}`,
where `ℓ` is the number of loops.

FAITHFULNESS NOTE: the paper says that `(M,T)` "with `ℓ` loops (which corresponds to `ℓ` of the
`F` characters)" has weight `∝ (2p/(1-p))^ℓ`. By its own table, `#loops = 1 + #F`. For
`p ∈ (0,1)` the two weights differ by a constant factor, so proportionality is unaffected. At
`p = 0` only the exponent `#F` is correct, so we use `#loops - 1 = #F`. -/
theorem fk_weight_map (p : unitInterval) (hp : (p : ℝ) < 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ c : ℝ≥0∞, ∀ (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (T : Finset (Fin (2 * n))),
      M.IsPlanar → M.EdgeClosed T →
        ProbabilityTheory.cond (mu p) {X | reduce (segment X 1 (2 * n)) = Reduced.empty}
            {X | M.Encodes r T (segment X 1 (2 * n))} =
          c * ENNReal.ofReal (2 * p / (1 - p)) ^ (M.numLoops T - 1) := by
  sorry

/-- **U13, part (d)** (l.879): for `q > 0`, `p = √q/(2+√q)` iff `2p/(1-p) = √q`. (At `p = 1` both
sides are false, also with Lean's convention `x/0 = 0`.) -/
theorem p_eq_iff_sqrt_q (p q : ℝ) (hq : 0 < q) :
    p = Real.sqrt q / (2 + Real.sqrt q) ↔ 2 * p / (1 - p) = Real.sqrt q := by
  sorry

/-- **U13, part (e)** (l.879): `√q^ℓ = q^{ℓ/2}`. -/
theorem sqrt_pow_eq_rpow (q : ℝ) (hq : 0 ≤ q) (ℓ : ℕ) :
    Real.sqrt q ^ ℓ = q ^ ((ℓ : ℝ) / 2) := by
  sorry

/-! ## U14: subexponential return probability (e.logprobtozero, l.883) -/

/-- **U14** (e.logprobtozero, l.883): `n⁻¹ log μ{X(1,n) = ∅} → 0`, along even `n`.

FAITHFULNESS NOTE: for odd `n` the event is empty (a word reducing to `∅` has even length), so
`log 0 = -∞` and the paper's limit only makes sense along even `n`. We write `n = 2m`. -/
theorem logprobtozero (p : unitInterval) :
    Tendsto (fun m : ℕ =>
        Real.log (mu p {X | window X 1 (2 * m) = Reduced.empty}).toReal / (2 * m : ℝ))
      atTop (𝓝 0) := by
  sorry

/-! ## U15: the infinite-volume limit (l.888-894) -/

/-- **U15** (l.892). Sample `X(1)…X(N)` conditioned on `X(1,N) = ∅`, pick `k` uniformly in
`{1, …, N}`, and recenter at `k`. As `N → ∞` (along even `N`), the law of the recentered sequence
converges locally to `μ`: for every finite window `S ⊆ ℤ` and every pattern `v`, the probability
that `X(k+i) = v(i)` for all `i ∈ S` tends to `μ{X(i) = v(i), i ∈ S}`.

FAITHFULNESS NOTE: the paper does not say what the recentered sequence is outside `[1,N]`. We keep
the `μ`-samples there (the conditioning only involves `X(1), …, X(N)`). This affects only a
fraction `O(|S|/N)` of the `k`, so it does not change the limit. Convergence in law of a
`Θ^ℤ`-valued process is expressed through cylinder events (local convergence). -/
theorem infinite_volume_limit (p : unitInterval) (S : Finset ℤ) (v : ℤ → Sym) :
    Tendsto (fun m : ℕ =>
        (∑ k ∈ Finset.Icc (1 : ℤ) (2 * m),
          (ProbabilityTheory.cond (mu p) {X | window X 1 (2 * m) = Reduced.empty}
            {X | ∀ i ∈ S, X (k + i) = v i}).toReal) / (2 * m : ℝ))
      atTop (𝓝 (mu p {X | ∀ i ∈ S, X i = v i}).toReal) := by
  sorry

end Sheffield
