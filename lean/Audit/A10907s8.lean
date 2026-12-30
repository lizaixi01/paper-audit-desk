import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s8

open MeasureTheory ProbabilityTheory

noncomputable def branches (L : ℕ) : Measure (Fin L → ℝ × ℝ) :=
  Measure.pi (fun _ => (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))

noncomputable def mrcBelow (L : ℕ) (Γ γ : ℝ) : ℝ :=
  (branches L {z | Γ * (∑ i : Fin L, ((z i).1 ^ 2 + (z i).2 ^ 2)) < γ}).toReal

noncomputable def formula25 (L : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ k ∈ Finset.range L, (1 / (k.factorial : ℝ)) * x ^ k

def claim_1 : Prop :=
  ∀ (L : ℕ) (Γ γ : ℝ), 0 < L → 0 < Γ → 0 ≤ γ →
    mrcBelow L Γ γ = formula25 L (γ / Γ)

end Audit.A10907s8
