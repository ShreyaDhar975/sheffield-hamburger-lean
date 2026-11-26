import SheffieldHamburger.Statements2
import SheffieldHamburger.Statements

/-!
# Statements for Sheffield, "Quantum gravity and inventory accumulation", part 3

This file states the remaining *theorem-like* claims of the paper that are not covered by the 106
statements of `Statements.lean` and `Statements2.lean`. All proofs are `sorry` here; the proofs are
in `Proofs/Remarks.lean` (namespace `Sheffield.Proved`, statements verbatim).
Line numbers refer to `source/hamburger.tex`.

Status: all 27 statements are proved, in `Proofs/Remarks.lean` and `Proofs/Remarks2.lean`
(checked verbatim, with axioms, by `CheckRemarks.lean`).

Conjectures, open problems and background results cited from other papers are *not* stated here
as theorems; they are stated as `Prop`-valued definitions in `Conjectures.lean`.

Conventions as in `Statements2.lean`: `FAITHFULNESS NOTE:` marks every deviation from the literal
text. All definitions are total. No axioms.

Main new items:
* (a) U9, l.808: `T ∪ T' ∪ Q` is a triangulation (`CombMap.tri`, `triangulation_spec`), and the
  tour passes through every triangle exactly once without crossing `T` or `T'`
  (`tour_triangles`).
* (b) l.814: the explored region `U_k` (the first `k` triangles of the tour) is a topological disk
  in the combinatorial sense, its boundary vertices are the root, the dual root and the burgers on
  the stack, burgers are added when their vertex first enters `U_k` and ordered when it first
  enters the interior (`explored_simply_connected`, `explored_boundary_eq_stack`,
  `explored_add_order`).
* l.810: the Mullin word records the walk (tree distance, dual tree distance)
  (`tree_distance_walk`).
* smaller claims from Sections 2-5 (worked examples, `p = 0`, `p = 1`, the phase transition,
  FK/Potts weight identity, loop counting, parameter relations of the appendix).
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield

/-! ## Section 4: the triangulation `T ∪ T' ∪ Q` (l.808) -/

namespace CombMap

variable {D : Type*} [DecidableEq D] (M : CombMap D)

/-- Rotation of the triangulation `T ∪ T' ∪ Q` (l.808). Darts are `(D ⊕ D) ⊕ D`: the darts
`inl x` are the darts of `Q(M)` (`inl (inl e)` at a vertex of `M`, `inl (inr e)` at a face of `M`,
as in `CombMap.quad`), and `inr d` is the dart of the diagonal of the quadrilateral of the edge of
`d`: for `d ∈ T` it is the `T`-edge itself (at the vertex of `d`), for `d ∉ T` it is the dual edge
(a `T'`-edge, at a face vertex of `Q`). The diagonal darts are inserted into the rotation of `Q`
at the corners of the quadrilateral that they split. -/
def triSigma (T : Finset D) : Equiv.Perm ((D ⊕ D) ⊕ D) where
  toFun x := match x with
    | .inl (.inl e) => if M.σ e ∈ T then .inr (M.σ e) else .inl (.inl (M.σ e))
    | .inl (.inr e) => if e ∈ T then .inl (.inr (M.σ⁻¹ (M.α e))) else .inr e
    | .inr d => if d ∈ T then .inl (.inl d) else .inl (.inr (M.σ⁻¹ (M.α d)))
  invFun x := match x with
    | .inl (.inl d) => if d ∈ T then .inr d else .inl (.inl (M.σ⁻¹ d))
    | .inl (.inr e) =>
      if M.α⁻¹ (M.σ e) ∈ T then .inl (.inr (M.α⁻¹ (M.σ e))) else .inr (M.α⁻¹ (M.σ e))
    | .inr d => if d ∈ T then .inl (.inl (M.σ⁻¹ d)) else .inl (.inr d)
  left_inv x := by
    rcases x with (e | e) | d
    · by_cases h : M.σ e ∈ T <;> simp [h]
    · by_cases h : e ∈ T <;> simp [h]
    · by_cases h : d ∈ T <;> simp [h]
  right_inv x := by
    rcases x with (e | e) | d
    · by_cases h : e ∈ T <;> simp [h]
    · by_cases h : M.α⁻¹ (M.σ e) ∈ T
      · have h' : (Equiv.symm M.α) (M.σ e) ∈ T := h
        simp [h']
      · have h' : (Equiv.symm M.α) (M.σ e) ∉ T := h
        simp [h']
    · by_cases h : d ∈ T <;> simp [h]

/-- The triangulation `T ∪ T' ∪ Q` (l.808) as a combinatorial map on `(D ⊕ D) ⊕ D`: the `Q`-edges
keep their edge involution and the diagonal of the edge `{d, α d}` has the two darts
`inr d`, `inr (α d)`. Its vertex set is `V ∪ F` (see `triangulation_spec`). -/
def tri (T : Finset D) : CombMap ((D ⊕ D) ⊕ D) :=
  ⟨M.triSigma T, Equiv.sumCongr M.quad.α M.α⟩

/-- The face permutation `σ ∘ α` of a combinatorial map, as a permutation. -/
def facePerm {E : Type*} (N : CombMap E) : Equiv.Perm E := N.σ * N.α

end CombMap

open CombMap

/-- **U9, part (d)** (l.808, triangulation). For a planar map `M` and *any* edge subset `T` (with
`T'` the duals of the edges not in `T`), the map `T ∪ T' ∪ Q` is a planar triangulation:
1. it is a planar map;
2. every face has degree `3`;
3. it has `2n` faces and `3n` edges, where `n = #edges(M)`;
4. its vertex set is `V ∪ F`: it has `#V + #F` vertices, and two `Q`-darts lie at the same vertex
   of the triangulation iff they lie at the same vertex of `Q`;
5. each triangle contains exactly one edge of `T ∪ T'` (and hence two edges of `Q`);
6. the `T`-diagonal of an edge `d ∈ T` starts at the vertex of `d` (the vertex of the `Q`-dart
   `inl d`), and the `T'`-diagonal of an edge `d ∉ T` starts at the face vertex of the `Q`-dart
   `inr d`.

FAITHFULNESS NOTE: the paper states this for a spanning tree `T` (l.808), and uses it for an
arbitrary edge subset at l.826-830 ("the set `𝒯` of triangles in `T ∪ T' ∪ Q`"). We state it for
an arbitrary edge subset, which covers both. The triangulation is built combinatorially (a
rotation system), which is our standing replacement for "embedded in the sphere". Brute-force
checked for all planar maps with at most 4 edges and all edge subsets. -/
theorem triangulation_spec {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    (M.tri T).IsPlanar ∧
      (∀ x, Function.minimalPeriod (M.tri T).facePerm x = 3) ∧
      (M.tri T).numFaces = 2 * M.numEdges ∧
      (M.tri T).numEdges = 3 * M.numEdges ∧
      (M.tri T).numVertices = M.numVertices + M.numFaces ∧
      (∀ x y : D ⊕ D, ((M.tri T).σ).SameCycle (.inl x) (.inl y) ↔ (M.quad.σ).SameCycle x y) ∧
      (∀ x, ∃! m, m < 3 ∧ (((M.tri T).facePerm)^[m] x).isRight) ∧
      (∀ d ∈ T, ((M.tri T).σ).SameCycle (.inr d) (.inl (.inl d))) ∧
      (∀ d ∉ T, ((M.tri T).σ).SameCycle (.inr d) (.inl (.inr d))) := by
  sorry

/-- **U9, part (e)** (l.808, l.826). The tour passes through the triangles of `T ∪ T' ∪ Q` one at a
time, crossing only `Q`-edges. The tour is at dart `d` when it crosses the `Q`-edge of the corner
between `σ⁻¹ d` and `d`, i.e. the `Q`-edge `{inl (σ⁻¹ d), inr (σ⁻¹ d)}` (in the convention of
`CombMap.quad` the `Q`-edge of `e` sits in the corner between `e` and `σ e`). Then:
1. the step from `d` to `tour d` goes through one triangle, which contains both `Q`-edges (the
   triangle of the face dart `inl (inr (σ⁻¹ d))` contains the vertex dart `inl (inl (σ⁻¹ (tour d)))`);
2. its third edge is the diagonal (`T`- or `T'`-edge) of the edge of `d`, so the tour never crosses
   an edge of `T` or `T'`, and the triangle lies in the quadrilateral of the edge of `d`;
3. different steps go through different triangles, and every triangle is the triangle of some
   step: each triangle is traversed exactly once.

FAITHFULNESS NOTE: stated for an arbitrary edge subset (the loops of l.826); for a spanning tree the
tour is a single cycle (`tour_single_cycle`), which is the situation of l.808. -/
theorem tour_triangles {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    (∀ d, ((M.tri T).facePerm).SameCycle (.inl (.inr (M.σ⁻¹ d)))
        (.inl (.inl (M.σ⁻¹ (M.tour T d))))) ∧
      (∀ d, ((M.tri T).facePerm).SameCycle (.inl (.inr (M.σ⁻¹ d))) (.inr d)) ∧
      (∀ d d', ((M.tri T).facePerm).SameCycle (.inl (.inr (M.σ⁻¹ d))) (.inl (.inr (M.σ⁻¹ d'))) →
        d = d') ∧
      (∀ x, ∃ d, ((M.tri T).facePerm).SameCycle (.inl (.inr (M.σ⁻¹ d))) x) := by
  sorry

/-! ## Section 4: the explored region `U_k` (l.814) -/

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

/-- The vertices of a combinatorial map, as the quotient by `σ`. -/
abbrev Vert {E : Type*} (N : CombMap E) : Type _ := Quot fun x y : E => N.σ x = y

/-- The edges of a combinatorial map, as the quotient by `α`. -/
abbrev Edg {E : Type*} (N : CombMap E) : Type _ := Quot fun x y : E => N.α x = y

/-- The faces of a combinatorial map, as the quotient by `σ ∘ α`. -/
abbrev Fac {E : Type*} (N : CombMap E) : Type _ := Quot fun x y : E => N.σ (N.α x) = y

/-- The dart sequence `e_i` of the tour from the root (l.808), `d_i = tour^i r`. -/
def tourDart (T : Finset D) (r : D) (i : ℕ) : D := (M.tour T)^[i] r

/-- The triangle traversed at step `i` (between the `Q`-edges crossed at times `i` and `i + 1`),
see `tour_triangles`. -/
def stepTri (T : Finset D) (r : D) (i : ℕ) : Fac (M.tri T) :=
  Quot.mk _ (.inl (.inr (M.σ⁻¹ (M.tourDart T r i))))

/-- The explored region `U_k` (l.814): the set of the first `k` triangles traversed. -/
def explored (T : Finset D) (r : D) (k : ℕ) : Set (Fac (M.tri T)) :=
  {f | ∃ i < k, M.stepTri T r i = f}

/-- A dart of the triangulation lies in `U_k` if its triangle does. -/
def InExplored (T : Finset D) (r : D) (k : ℕ) (x : (D ⊕ D) ⊕ D) : Prop :=
  (Quot.mk _ x : Fac (M.tri T)) ∈ M.explored T r k

/-- The vertices of the closure of `U_k`: the vertices of its triangles. -/
def exploredVerts (T : Finset D) (r : D) (k : ℕ) : Set (Vert (M.tri T)) :=
  {v | ∃ x, Quot.mk _ x = v ∧ M.InExplored T r k x}

/-- The edges of the closure of `U_k`: the edges of its triangles. -/
def exploredEdges (T : Finset D) (r : D) (k : ℕ) : Set (Edg (M.tri T)) :=
  {e | ∃ x, Quot.mk _ x = e ∧ M.InExplored T r k x}

/-- The Euler characteristic `V - E + F` of the closure of `U_k` (as a 2-complex). -/
def exploredEuler (T : Finset D) (r : D) (k : ℕ) : ℤ :=
  ((M.exploredVerts T r k).ncard : ℤ) - (M.exploredEdges T r k).ncard + (M.explored T r k).ncard

/-- The boundary vertices of `U_k`: vertices of `U_k` incident to a triangle outside `U_k`. -/
def exploredBoundary (T : Finset D) (r : D) (k : ℕ) : Set (Vert (M.tri T)) :=
  {v | v ∈ M.exploredVerts T r k ∧ ∃ x, Quot.mk _ x = v ∧ ¬ M.InExplored T r k x}

/-- The interior vertices of `U_k`: vertices all of whose triangles lie in `U_k`. -/
def exploredInterior (T : Finset D) (r : D) (k : ℕ) : Set (Vert (M.tri T)) :=
  {v | v ∈ M.exploredVerts T r k ∧ ∀ x, Quot.mk _ x = v → M.InExplored T r k x}

/-- The root (l.808): the vertex-of-`M` endpoint of the `Q`-edge crossed at time `0`. -/
def rootVert (T : Finset D) (r : D) : Vert (M.tri T) := Quot.mk _ (.inl (.inl (M.σ⁻¹ r)))

/-- The dual root (l.808): the face endpoint of the `Q`-edge crossed at time `0`. -/
def dualRootVert (T : Finset D) (r : D) : Vert (M.tri T) := Quot.mk _ (.inl (.inr (M.σ⁻¹ r)))

/-- The vertex of the burger produced at step `i` (l.814): the vertex reached at time `i + 1`,
namely the `V`-endpoint of the next `Q`-edge for a hamburger (a step across a `T`-edge) and its
`F`-endpoint for a cheeseburger (a step across a `T'`-edge). Hamburgers are vertices of `T`,
cheeseburgers vertices of `T'`. -/
def burgerVert (T : Finset D) (r : D) (i : ℕ) : Vert (M.tri T) :=
  if M.tourDart T r i ∈ T then Quot.mk _ (.inl (.inl (M.σ⁻¹ (M.tourDart T r (i + 1)))))
  else Quot.mk _ (.inl (.inr (M.σ⁻¹ (M.tourDart T r (i + 1)))))

end CombMap

/-- **l.814, simple connectivity of `U_k`.** Let `T` be a spanning tree and `N = 2n` the number of
darts. Then:
1. every triangle is traversed at exactly one time `i < N`;
2. consecutive triangles share an edge (the `Q`-edge crossed between them), so both `U_k` and its
   complement are connected through shared edges;
3. for `1 ≤ k < N` the closure of `U_k` has Euler characteristic `V - E + F = 1`, and at `k = N`
   (the whole sphere) it is `2`.

FAITHFULNESS NOTE: "simply connected" is replaced by its combinatorial content. A union of
triangles of a sphere triangulation that is connected, has connected complement and Euler
characteristic `1` is a closed disk (possibly pinched); the step from these combinatorial facts to
topological simple connectivity (Alexander duality / Jordan-Schoenflies) is not formalized. The
paper says "for all `k`"; at `k = 0` the region is empty and at `k = N` it is the sphere.
Brute-force checked for all tree-rooted planar maps with at most 4 edges. -/
theorem explored_simply_connected {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) :
    (∀ f : Fac (M.tri T), ∃! i, i < Fintype.card D ∧ M.stepTri T r i = f) ∧
      (∀ i, ∃ x, (Quot.mk _ x : Fac (M.tri T)) = M.stepTri T r i ∧
        (Quot.mk _ ((M.tri T).α x) : Fac (M.tri T)) = M.stepTri T r (i + 1)) ∧
      (∀ k, 1 ≤ k → k < Fintype.card D → M.exploredEuler T r k = 1) ∧
      M.exploredEuler T r (Fintype.card D) = 2 := by
  sorry

/-- **l.814, boundary of `U_k` = stack.** Let `T` be a spanning tree, `w` the Mullin word and
`N = 2n`. Then:
1. the burger vertices of different burger positions are different, and differ from the root and
   the dual root (every vertex of `T` other than the root is one hamburger, every vertex of `T'`
   other than the dual root is one cheeseburger);
2. for `1 ≤ k < N`, the boundary vertices of `U_k` other than the root and the dual root are
   exactly the vertices of the burgers on the stack at time `k`, i.e. of the burgers of the reduced
   word `X(1,k)` (the stack of `matchRun`, whose burger list is the burger stack of `reduce`).

FAITHFULNESS NOTE: the paper says "outer boundary vertices"; since `U_k` is a disk
(`explored_simply_connected`) all boundary vertices are outer. The stack is identified through
`matchRun`, which tracks positions; `(matchRun w).stack.map Prod.snd = (reduce w).burgers` is
part of the statement. Brute-force checked for all tree-rooted planar maps with at most 4 edges. -/
theorem explored_boundary_eq_stack {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) :
    (∀ i j, i < Fintype.card D → j < Fintype.card D →
        (∃ b, (M.mullinWord r T)[i]? = some (.burger b)) →
        (∃ b, (M.mullinWord r T)[j]? = some (.burger b)) →
        M.burgerVert T r i = M.burgerVert T r j → i = j) ∧
      (∀ i, i < Fintype.card D → (∃ b, (M.mullinWord r T)[i]? = some (.burger b)) →
        M.burgerVert T r i ≠ M.rootVert T r ∧ M.burgerVert T r i ≠ M.dualRootVert T r) ∧
      (∀ k, ((matchRun ((M.mullinWord r T).take k)).stack.map Prod.snd =
        (reduce ((M.mullinWord r T).take k)).burgers)) ∧
      ∀ k, 1 ≤ k → k < Fintype.card D →
        M.exploredBoundary T r k = {M.rootVert T r, M.dualRootVert T r} ∪
          {v | ∃ q ∈ (matchRun ((M.mullinWord r T).take k)).stack, M.burgerVert T r q.1 = v} := by
  sorry

/-- **l.814, burgers and vertices.** With `T` a spanning tree and `w` its Mullin word: a burger
produced at step `i` is added the first time its vertex is part of `U_k` (it is a vertex of
`U_{i+1}` but not of `U_i`), and if it is ordered at step `j` (`FinMatch w i j`), then this is the
first time its vertex lies in the interior of `U_k` (it is interior to `U_{j+1}` but not to
`U_j`). Brute-force checked for all tree-rooted planar maps with at most 4 edges. -/
theorem explored_add_order {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) (i : ℕ)
    (hi : i < Fintype.card D) (hb : ∃ b, (M.mullinWord r T)[i]? = some (.burger b)) :
    (M.burgerVert T r i ∈ M.exploredVerts T r (i + 1) ∧
        M.burgerVert T r i ∉ M.exploredVerts T r i) ∧
      ∀ j, FinMatch (M.mullinWord r T) i j →
        M.burgerVert T r i ∈ M.exploredInterior T r (j + 1) ∧
          M.burgerVert T r i ∉ M.exploredInterior T r j := by
  sorry

/-! ## Section 4: the lattice walk of the Mullin bijection (l.810) -/

namespace CombMap

variable {D : Type*} [DecidableEq D] (M : CombMap D)

/-- The graph of the edges of `T` on the vertices of `M` (loops dropped). -/
def edgeGraph (T : Finset D) : SimpleGraph (Vert M) :=
  SimpleGraph.fromRel fun u v => ∃ d ∈ T, Quot.mk _ d = u ∧ Quot.mk _ (M.α d) = v

end CombMap

/-- **l.810, the lattice walk.** Let `T` be a spanning tree and `d_i = tour^i r`. Let `d_1(e_i)` be
the number of `T`-edges between the vertex of `d_i` and the root (the vertex of `r`), and
`d_2(e_i)` the number of `T'`-edges between the dual vertex (face) of `d_i` and the dual root (the
face of `r`). Then `(d_1(e_i), d_2(e_i))` is the walk whose steps are recorded by the Mullin word:
`H`/`h` move the first coordinate up/down, `C`/`c` the second.

FAITHFULNESS NOTE: the paper defines the word *from* this walk; we defined `mullinWord` by first
and second visits (`Statements2.lean`), and this theorem states that the two definitions agree. The
tree distance is the graph distance in `T` (resp. in `T'` on the dual map). The `Q`-edge `e_i` has
`V`-endpoint the vertex of `d_i` and `F`-endpoint the face of `d_i` in the dual map. Brute-force
checked for all tree-rooted planar maps with at most 4 edges. -/
theorem tree_distance_walk {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) (i : ℕ)
    (hi : i ≤ Fintype.card D) :
    ((M.edgeGraph T).dist (Quot.mk _ r) (Quot.mk _ ((M.tour T)^[i] r)) : ℤ) =
        (((M.mullinWord r T).take i).map Sym.hVal).sum ∧
      ((M.dual.edgeGraph (Finset.univ \ T)).dist (Quot.mk _ r) (Quot.mk _ ((M.tour T)^[i] r)) : ℤ) =
        (((M.mullinWord r T).take i).map Sym.cVal).sum := by
  sorry

/-! ## Section 4: loops for arbitrary edge sets (l.826-848) -/

/-- **l.826**: for an arbitrary edge subset `T` the tour is a permutation of the darts, so its
cycles (the loops) together cross every `Q`-edge exactly once. -/
theorem tour_bijective {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) : Function.Bijective (M.tour T) := by
  sorry

/-- **l.834 (loop merging)**: replacing the edge of `e` by its dual (or the dual edge by the
edge), i.e. flipping the diagonal of one quadrilateral, changes the loops as follows: if the two
darts `e`, `α e` lie on different loops, the flip decreases the
number of loops by one; if they lie on the same loop, it increases it by one.

FAITHFULNESS NOTE: the paper flips, for each component `C_j` of `𝒯 \ L_0`, the diagonal of the last
triangle of `L_0` adjacent to `C_j`, and says this joins one loop to `L_0`. The general flip
statement is the combinatorial content: loops are cycles of the tour, and a diagonal flip
composes the tour with a transposition of `e` and `α e`. -/
theorem flip_numLoops {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) (e : D) :
    let T₂ := symmDiff T {e, M.α e}
    (¬ (∃ k, (M.tour T)^[k] e = M.α e) → M.numLoops T₂ + 1 = M.numLoops T) ∧
      ((∃ k, (M.tour T)^[k] e = M.α e) →
        M.numLoops T₂ = M.numLoops T + 1) := by
  sorry

/-- **l.834**: the merging procedure stops exactly at a single loop, which divides a spanning tree
from a dual spanning tree: an edge subset has a single loop iff it is a spanning tree. -/
theorem numLoops_eq_one_iff {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    M.numLoops T = 1 ↔ M.IsSpanningTree T := by
  sorry

/-- **l.848**: every cluster (component of `T`) and every dual cluster (component of `T'`) has a
unique loop tracing its outer boundary, except that the root loop `L_0` traces both an outer
cluster and an outer dual cluster. Counted: `#loops = #components(T) + #components(T') - 1`.

FAITHFULNESS NOTE: only this count is stated. The paper's structural claim (each loop `L ≠ L_0` is
the outer boundary of exactly one cluster or one dual cluster, there are two types of loops
according to which side the cluster lies on, and every cluster and dual cluster has a unique
outer-boundary loop) is not formalized; it needs the inside/outside of a loop on the sphere,
which the combinatorial setting does not provide directly (see `claims_not_stated.md`). -/
theorem numLoops_eq_components {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    (M.numLoops T : ℤ) = M.numComponents T + M.dual.numComponents (Finset.univ \ T) - 1 := by
  sorry

/-! ## Section 4.2: the FK model (l.876-881) -/

/-- **l.881 (combinatorial identity)**: for a fixed planar map and any edge subset `T`,
`#loops(T) + #V = 2 #components(T) + #edges(T)`. -/
theorem numLoops_add_numVertices {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    M.numLoops T + M.numVertices = 2 * M.numComponents T + T.card / 2 := by
  sorry

/-- **l.881**: conditionally on the map `M`, the law of the edge set `T` (from the
FK-weighted map law of l.878-881) is the self-dual Fortuin-Kasteleyn random-cluster measure on
`M`: `P(T | M) ∝ q^{#components(T)} (√q)^{#edges(T)}`, with `√q = 2p/(1-p)`.

Formalization: for `p ∈ (0,1)`, `q = (2p/(1-p))^2` and every fixed rooted planar map `(M, r)` with
`n ≥ 1` edges there is a constant `c` (depending on `M`, `r`) such that the conditional probability
that the word `X(1)…X(2n)` (given `X(1,2n) = ∅`) encodes `(M, r, T)` is
`c · q^{#comp(T)} · √q^{#edges(T)}` for every edge subset `T`.

FAITHFULNESS NOTE: the FK random-cluster weight of `T` is `y^{|T|} q^{k(T)}`, and the self-dual
point of a planar map is `y = √q`. The paper's further remark that this model "is in turn related to
the critical `q`-state Potts model" is background (see `Conjectures.lean`). -/
theorem fk_selfdual_law (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1) (n : ℕ)
    (hn : 1 ≤ n) (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (hM : M.IsPlanar) :
    ∃ c : ℝ≥0∞, ∀ T : Finset (Fin (2 * n)), M.EdgeClosed T →
      ProbabilityTheory.cond (mu p) {X | reduce (segment X 1 (2 * n)) = Reduced.empty}
          {X | M.Encodes r T (segment X 1 (2 * n))} =
        c * ENNReal.ofReal ((2 * p / (1 - p)) ^ 2) ^ M.numComponents T *
          ENNReal.ofReal (2 * p / (1 - p)) ^ (T.card / 2) := by
  sorry

/-! ## Worked examples (l.195-277, l.810, l.845) -/

/-- The word `C H c c F c C h H` of l.202-210. -/
def exampleWord : List Sym :=
  [.burger .C, .burger .H, .order .C, .order .C, .flex, .order .C, .burger .C, .order .H,
    .burger .H]

/-- **l.200-212**: the reduced words `X(1,k)`, `k = 1, …, 9`, of the forward example. -/
theorem example_forward :
    (List.range 9).map (fun k => reduce (exampleWord.take (k + 1))) =
      [⟨[], [.C]⟩, ⟨[], [.C, .H]⟩, ⟨[], [.H]⟩, ⟨[.ord .C], [.H]⟩, ⟨[.ord .C], []⟩,
        ⟨[.ord .C, .ord .C], []⟩, ⟨[.ord .C, .ord .C], [.C]⟩, ⟨[.ord .C, .ord .C, .ord .H], [.C]⟩,
        ⟨[.ord .C, .ord .C, .ord .H], [.C, .H]⟩] := by
  sorry

/-- The symbols `X(0), X(-1), …, X(-8)` of the backward example (l.225-233). -/
def exampleBackward : List Sym :=
  [.order .C, .burger .H, .burger .H, .burger .C, .flex, .order .C, .burger .H, .burger .C,
    .burger .C]

/-- **l.223-235**: the reduced words `X(-k,0)`, `k = 0, …, 8`, of the backward example. -/
theorem example_backward :
    (List.range 9).map (fun k => reduce (exampleBackward.take (k + 1)).reverse) =
      [⟨[.ord .C], []⟩, ⟨[.ord .C], [.H]⟩, ⟨[.ord .C], [.H, .H]⟩, ⟨[], [.H, .H]⟩,
        ⟨[.flex], [.H, .H]⟩, ⟨[.ord .C, .flex], [.H, .H]⟩, ⟨[.ord .C], [.H, .H]⟩,
        ⟨[], [.H, .H]⟩, ⟨[], [.C, .H, .H]⟩] := by
  sorry

/-- **l.277**: in the forward example, the matches inside `{1, …, 9}` are exactly `φ(3) = 1` and
`φ(5) = 2` (0-indexed: `(0, 2)` and `(1, 4)`); all other symbols are matched outside. -/
theorem example_matches : (matchRun exampleWord).pairs = [(0, 2), (1, 4)] := by
  sorry

/-- The word of Figure `planarmapfigstree` (l.810). -/
def figureTreeWord : List Sym :=
  [.burger .C, .burger .C, .burger .C, .burger .H, .burger .C, .burger .H, .burger .H, .order .C,
   .burger .H, .order .C, .order .C, .order .C, .burger .C, .burger .C, .order .H, .burger .H,
   .order .C, .burger .H, .order .C, .burger .C, .burger .C, .order .H, .burger .C, .order .H,
   .order .H, .order .C, .order .C, .order .H, .burger .H, .order .H, .order .H, .order .C]

/-- The word of Figure `planarmapfigsloops` (l.845). -/
def figureLoopsWord : List Sym :=
  [.burger .C, .burger .H, .order .C, .burger .H, .burger .C, .burger .C, .burger .C, .order .H,
   .burger .C, .burger .C, .burger .C, .order .H, .order .C, .burger .H, .burger .H, .order .C,
   .burger .H, .order .C, .order .C, .burger .H, .order .C, .burger .C, .burger .C, .order .H,
   .order .H, .flex, .order .H, .flex, .burger .H, .flex, .flex, .flex]

/-- **l.810, l.845**: the two figure words are valid encodings: words of length `2n = 32` with
`W̄ = ∅`; the first has no `F` (a spanning tree), the second has `5` symbols `F` (so its map has
`6` loops by `encodes_statistics`). -/
theorem figure_words :
    (figureTreeWord.length = 32 ∧ Sym.flex ∉ figureTreeWord ∧
        reduce figureTreeWord = Reduced.empty) ∧
      (figureLoopsWord.length = 32 ∧ figureLoopsWord.count .flex = 5 ∧
        reduce figureLoopsWord = Reduced.empty) := by
  sorry

/-! ## Sections 2-3: smaller claims -/

/-- **l.378**: on the event `X(0) = F` (and `J < ∞`), `φ(0) = -J`. -/
theorem phi_zero_of_flex (X : Seq) (hX : X 0 = .flex)
    (hJ : ∃ j : ℕ, 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []) :
    phi X 0 = some (-(Jtime X : ℤ)) := by
  sorry

/-- The law of a fair `±1` step. -/
def pmOneLaw : Measure ℤ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

/-- **l.282, l.347, l.468**: the count walk is a simple random walk regardless of `p`: the
increments `𝒞(X(n)) = ±1` are i.i.d. fair signs. Consequently the law of `K` (l.468) does not
depend on `p`. -/
theorem cnt_law (p : unitInterval) :
    (mu p).map (fun X n => (X n).cnt) = Measure.infinitePi (fun _ : ℤ => pmOneLaw) ∧
      ∀ q : unitInterval, (mu p).map Ktime = (mu q).map Ktime := by
  sorry

/-- The uniform law on the four steps `(±1, ±1)`. -/
def diagStepLaw : Measure (ℤ × ℤ) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (1, 1) + Measure.dirac (1, -1) + Measure.dirac (-1, 1) +
    Measure.dirac (-1, -1))

/-- **l.329, l.347**: when `p = 0`, `Y = X` a.s. and the steps `(𝒟(n), 𝒞(n))` are i.i.d. uniform
on `{±1}²`: `A_n` is a simple random walk on `{x + y even}`, and `𝒟_n`, `𝒞_n` are independent
simple random walks. -/
theorem p_zero_walk (p : unitInterval) (hp : (p : ℝ) = 0) :
    (∀ᵐ X ∂(mu p), ∀ n, Y X n = X n) ∧
      (mu p).map (fun X n => ((X n).disc, (X n).cnt)) =
        Measure.infinitePi (fun _ : ℤ => diagStepLaw) := by
  sorry

/-- The uniform law on `{C, H}`. -/
def fairBurgerLaw : Measure Burger :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac .C + (1 / 2 : ℝ≥0∞) • Measure.dirac .H

/-- **l.329, l.347**: when `p = 1`, for each fixed `n` the burger stack `X(-∞,n)` (read from the
top) is an i.i.d. sequence of fair `C`/`H` symbols. -/
theorem p_one_stack_iid (p : unitInterval) (hp : (p : ℝ) = 1) (n : ℤ) :
    (mu p).map (fun X => pastStackSeq X n) = Measure.infinitePi (fun _ : ℕ => fairBurgerLaw) := by
  sorry

/-- **l.620**: for a fixed valid initial stack `S₀` and `N`, `Var[𝒞_N] = N` and
`Var[𝒟_N] ≤ 4N`. -/
theorem variance_C_D (p : unitInterval) (S₀ : EStack) (hS₀ : S₀.Valid) (N : ℕ) :
    variance (fun X => (S₀.Cfrom X N : ℝ)) (mu p) = N ∧
      variance (fun X => (S₀.Dfrom X N : ℝ)) (mu p) ≤ 4 * N := by
  sorry

/-- **l.752, l.758**: if `p < 1/2`, the number of `F` symbols in `X(1,n)` is `o(√n)`, in
expectation (hence with probability tending to one).

FAITHFULNESS NOTE: the paper says "with probability tending to 1"; the expectation form is
stronger. -/
theorem flex_count_small (p : unitInterval) (hp : (p : ℝ) < 1 / 2) :
    Tendsto (fun n : ℕ => (∫ X, ((window X 1 n).toWord.count .flex : ℝ) ∂(mu p)) / Real.sqrt n)
      atTop (𝓝 0) ∧
      TendstoInMeasure (mu p)
        (fun (n : ℕ) X => ((window X 1 n).toWord.count .flex : ℝ) / Real.sqrt n) atTop
        (fun _ => 0) := by
  sorry

/-- **Abstract (l.133), l.159, l.350: the phase transition at `p = 1/2`.** `α = 0` iff
`p ≥ 1/2`. If `p ≥ 1/2` there are no macroscopic inventory imbalances: `n^{-1/2} max_{j<nt} |𝒟_j|
→ 0` in probability, while `Var[𝒞_n] = n`. If `p < 1/2` the imbalance is diffusive:
`Var[𝒟_n]/n → 1 - 2p > 0`. -/
theorem phase_transition (p : unitInterval) :
    (alpha p = 0 ↔ 1 / 2 ≤ (p : ℝ)) ∧
      (1 / 2 ≤ (p : ℝ) → ∀ t : ℝ, 0 < t →
        TendstoInMeasure (mu p) (fun (n : ℕ) X => (maxAbsD X n t : ℝ) / Real.sqrt n) atTop
          (fun _ => 0)) ∧
      (∀ n : ℕ, variance (fun X => (Cwalk X n : ℝ)) (mu p) = n) ∧
      ((p : ℝ) < 1 / 2 → 0 < 1 - 2 * (p : ℝ) ∧
        Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 (1 - 2 * p))) := by
  sorry

/-- The contour walk of the tree: net number of hamburgers, `#H - #h` in `Y(1,n)` (`n ≥ 0`). -/
def hContour (X : Seq) (n : ℤ) : ℤ := walk (fun k => (Y X k).hVal) n

/-- The contour walk of the dual tree: net number of cheeseburgers, `#C - #c` in `Y(1,n)`. -/
def cContour (X : Seq) (n : ℤ) : ℤ := walk (fun k => (Y X k).cVal) n

/-- **l.906**: the tree and dual tree contour walks (whose branches are `X(-∞,n)` and `X(n,∞)`)
differ by `𝒟`: `hContour - cContour = 𝒟` and `hContour + cContour = 𝒞` (up to `F` symbols of `Y`,
a null event). Hence for `p ≥ 1/2` the rescaled tree and dual tree contours are asymptotically
identical: `n^{-1/2} max_{j<nt} |hContour_j - cContour_j| → 0` in probability.

FAITHFULNESS NOTE: the paper phrases the conclusion as "the spanning tree and the dual spanning tree
converge in law to a.s. identical continuum random trees". The identification of the limit with a
continuum random tree (coded by Brownian motion) is the standard coding of trees by contour
functions and is not formalized; we state the convergence of the difference of the contours. -/
theorem contours_identical (p : unitInterval) :
    (∀ X n, Dwalk X n = hContour X n - cContour X n) ∧
      (∀ X n, (∀ k, Y X k ≠ .flex) → Cwalk X n = hContour X n + cContour X n) ∧
      (1 / 2 ≤ (p : ℝ) → ∀ t : ℝ, 0 < t →
        TendstoInMeasure (mu p)
          (fun (n : ℕ) X => (((Finset.Ico 1 ⌈(n : ℝ) * t⌉₊).sup
            (fun j => (hContour X j - cContour X j).natAbs) : ℕ) : ℝ) / Real.sqrt n) atTop
          (fun _ => 0)) := by
  sorry

/-- **l.580**: if `u` consists of `m` burgers and `v` of `m` orders, then `\overline{uv}` is a
sequence of orders of one type (`c` or `h`) followed by a same-length sequence of burgers of the
opposite type. -/
theorem bottleneck_word_shape (u v : List Sym) (hu : ∀ s ∈ u, s.isBurger = true)
    (hv : ∀ s ∈ v, s.isBurger = false) (hlen : u.length = v.length) :
    ∃ (b : Burger) (k : ℕ), reduce (u ++ v) = ⟨List.replicate k (.ord b), List.replicate k b.swap⟩ := by
  sorry

/-! ## Section 5 / appendix: parameter relations (l.133, l.881, l.921) -/

/-- **Abstract l.133**: under `p = √q/(2+√q)` the phase transition `p = 1/2` is at `q = 4`, and
`p < 1/2` iff `q < 4`. -/
theorem phase_transition_q (q : ℝ) (hq : 0 ≤ q) :
    (Real.sqrt q / (2 + Real.sqrt q) = 1 / 2 ↔ q = 4) ∧
      (Real.sqrt q / (2 + Real.sqrt q) < 1 / 2 ↔ q < 4) := by
  sorry

/-- **l.921 (footnote)**: the parameter matching of Duplantier-Miller-Sheffield. For
`κ ∈ (4, 8]`, put `q = 2 + 2 cos(8π/κ)`, `γ = √(16/κ)` and `p = √q/(2+√q)`. Then
`q ∈ [0, 4)`, `γ ∈ [√2, 2)`, `p ∈ [0, 1/2)`; `κ = 8` corresponds to `p = 0`. Moreover
`p/(1-p) = -cos(4π/κ)`, and this is the correlation of the two coordinates `L = (B² + B¹)/2`,
`R = (B² - B¹)/2` of the limit of Theorem T1 (`Var B¹_t = α t`, `α = 1 - 2p`), which is
`(1-α)/(1+α)`.

FAITHFULNESS NOTE: the footnote only lists the relations and ranges; that the ranges correspond
and the correlation identity are elementary consequences that we state explicitly (the DMS theorem
itself, identifying the limit with CLE-decorated LQG, is background, see `Conjectures.lean`). -/
theorem dms_parameters (κ : ℝ) (hκ : 4 < κ) (hκ8 : κ ≤ 8) :
    let q := 2 + 2 * Real.cos (8 * Real.pi / κ)
    let γ := Real.sqrt (16 / κ)
    let p := Real.sqrt q / (2 + Real.sqrt q)
    (0 ≤ q ∧ q < 4) ∧ (Real.sqrt 2 ≤ γ ∧ γ < 2) ∧ (0 ≤ p ∧ p < 1 / 2) ∧
      (κ = 8 ↔ p = 0) ∧ p / (1 - p) = -Real.cos (4 * Real.pi / κ) ∧
      (1 - alpha p) / (1 + alpha p) = p / (1 - p) := by
  sorry

end Sheffield
