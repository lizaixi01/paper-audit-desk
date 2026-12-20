import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s5

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator ENNReal
abbrev Vector (d : ℕ) := Fin d → ℝ
noncomputable def euclid {d : ℕ} (x : Vector d) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
def outer {d : ℕ} (x : Vector d) : Mat d := fun i j => x i*x j
noncomputable def secondMoment {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (y : Ω → Vector d) : Mat d := fun i j => ∫ w, outer (y w) i j ∂P
noncomputable def empirical {d q : ℕ} {Ω : Type} (ys : Fin q → Ω → Vector d) (w : Ω) : Mat d :=
  fun i j => (∑ k : Fin q, outer (ys k w) i j) / (q : ℝ)
def claim_1 : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ (d q : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (y : Ω → Vector d) (M : ℝ) (ys : Fin q → Ω → Vector d),
      0 < q → Measurable y → (∀ w, euclid (y w) ≤ M) → ‖secondMoment P y‖ ≤ 1 →
      iIndepFun ys P → (∀ k,IdentDistrib (ys k) y P P) →
      (∫ w, ‖empirical ys w - secondMoment P y‖ ∂P) ≤
        min (C * M * Real.sqrt (Real.log q / q)) 1

end Audit.A3808s5
