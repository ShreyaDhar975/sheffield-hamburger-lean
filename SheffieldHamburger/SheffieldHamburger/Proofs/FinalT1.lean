import SheffieldHamburger.Proofs.Brownian
import SheffieldHamburger.Proofs.BrownianWalk
import SheffieldHamburger.Proofs.BrownianS7
import SheffieldHamburger.Proofs.Fractions2

/-!
# T1 (`brownianlimit`), verbatim, with every input discharged

* tightness: `BM.T1_tight` from the proved L12 `Sheffield.Proved.wordlength`;
* limit path: `BM.T1_charFun_bm`;
* walk's finite-dimensional limits: `BM.T1_charFun_walk_proved`, which needs
  - L1 = `Sheffield.Proved.pchivariance` (Fractions2.lean),
  - L12 = `Sheffield.Proved.wordlength` (Tails.lean),
  - `hEF` = `BM.T1_EF_small`, which needs S7 = `BM.S7_burgerless_proved` (BrownianS7.lean).
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved

theorem brownianlimit (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (F : BoundedContinuousFunction C(Set.Icc (-T) T, ℝ × ℝ) ℝ) :
    (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPath X ε T)) (mu p)) ∧
    Tendsto (fun ε => ∫ X, F (rescaledPath X ε T) ∂(mu p)) (𝓝[>] 0)
      (𝓝 (∫ ω, F (bmLimitPath B (alpha p) T ω) ∂P')) :=
  brownianlimit_of_inputs p T hT P' B hB hind F (fun I L =>
    BM.T1_charFun_walk_proved p T hT (Sheffield.Proved.pchivariance p)
      (Sheffield.Proved.wordlength p)
      (fun hchi => BM.T1_EF_small p hchi (BM.S7_burgerless_proved p hchi)) I L)

end Sheffield.Proved

#print axioms Sheffield.Proved.brownianlimit
