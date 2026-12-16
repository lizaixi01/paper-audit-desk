import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s1

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

abbrev V (d : ℕ) := Fin d → ℝ

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

noncomputable def sqLen (v : V d) : ℝ := ∑ j, v j ^ 2

noncomputable def gradAt (w w₀ : V d) (x : Ω → V d) (ξ : Ω → ℝ)
    (k : Fin d) (ω : Ω) : ℝ :=
  (dotProduct (x ω) w - (dotProduct (x ω) w₀ + ξ ω)) * x ω k

noncomputable def moment (P : Measure Ω) (g : Ω → ℝ) (a : ℕ) : ℝ :=
  ∫ ω, |g ω - ∫ z, g z ∂P| ^ a ∂P

noncomputable def skew (P : Measure Ω) (g : Ω → ℝ) : ℝ :=
  moment P g 3 / (moment P g 2) ^ ((3:ℝ) / 2)

def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ}, 0 < d → ∀ (w w₀ : V d) (x : Ω → V d) (ξ : Ω → ℝ) (σ : ℝ≥0),
    iIndepFun (fun j ω => x ω j) P →
    (∀ j, HasLaw (fun ω => x ω j)
      ((2 : ENNReal)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ENNReal)⁻¹ • Measure.dirac (1 : ℝ)) P) →
    HasLaw ξ (gaussianReal 0 (σ^2)) P → IndepFun x ξ P →
    (∑ k, moment P (gradAt w w₀ x ξ k) 2) =
      ((d : ℝ) - 1) * sqLen (w - w₀) + d * (σ : ℝ)^2 ∧
    ∀ k, |skew P (gradAt w w₀ x ξ k)| ≤ 480

end Audit.A4535s1
