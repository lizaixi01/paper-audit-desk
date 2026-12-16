import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s10

open MeasureTheory ProbabilityTheory

noncomputable def pinelisConstant (n θ M σ ν₂ ν₃ ς : ℝ) : ℝ :=
  let a := M / (2 * σ)
  let C₂₀ := a * (2 * (2 / Real.pi) ^ ((1 : ℝ) / 6))
  let C₂₁ := a * (2 + (2 : ℝ) ^ ((2 : ℝ) / 3) / n ^ ((1 : ℝ) / 6))
  let C₃₀ := a * ((8 / Real.pi) ^ ((1 : ℝ) / 6) / n ^ ((1 : ℝ) / 3))
  let C₃₁ := a * (2 / Real.sqrt n)
  let C₄ := min (ν₂ ^ 2 / (θ ^ 2 * Real.sqrt n))
    ((2 * ν₂ ^ 3 + ν₃ ^ 3 / Real.sqrt n) / (θ ^ 3 * n))
  0.1393 + 2.3356 * ς ^ 3 + (C₂₀ + C₂₁ * ς) * ν₂ ^ 2 +
    (C₃₀ + C₃₁ * ς) * ν₃ ^ 2 + C₄

-- Y 0 is X, and Y i.succ ranges over the n observations in the sample mean.
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (ℓ : E →ₗ[ℝ] ℝ) (θ M : ℝ),
    0 < θ → 0 < M →
    (∀ x : E, ‖x‖ ≤ θ → |f x - ℓ x| ≤ M / 2 * ‖x‖ ^ 2) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (D : Measure E) [IsProbabilityMeasure D] (n : ℕ) (Y : Fin (n + 1) → Ω → E),
      0 < n → iIndepFun Y P → (∀ i, HasLaw (Y i) D P) →
      let X := Y 0
      let barX := fun ω : Ω => (1 / (n : ℝ)) • ∑ i : Fin n, Y i.succ ω
      Integrable X P → (∫ ω, X ω ∂P) = 0 →
      Integrable (fun ω => (ℓ (X ω)) ^ 2) P →
      Integrable (fun ω => |ℓ (X ω)| ^ 3) P →
      Integrable (fun ω => ‖X ω‖ ^ 2) P →
      Integrable (fun ω => ‖X ω‖ ^ 3) P →
      AEMeasurable (fun ω => f (barX ω)) P →
      let σ := Real.sqrt (∫ ω, (ℓ (X ω)) ^ 2 ∂P)
      let ν₂ := Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)
      let ν₃ := (∫ ω, ‖X ω‖ ^ 3 ∂P) ^ ((1 : ℝ) / 3)
      let ς := (∫ ω, |ℓ (X ω)| ^ 3 ∂P) ^ ((1 : ℝ) / 3) / σ
      0 < σ → ∀ z : ℝ,
        |P.real {ω | f (barX ω) / (σ / Real.sqrt n) ≤ z} -
          (gaussianReal 0 1).real (Set.Iic z)| ≤
          pinelisConstant n θ M σ ν₂ ν₃ ς / Real.sqrt n

end Audit.A4535s10
