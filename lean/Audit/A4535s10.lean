import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s10

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

noncomputable def rate (n : ℕ) (θ A σ u v s : ℝ) : ℝ :=
  let b := A / (2 * σ)
  let c20 := b * (2 * (2 / Real.pi) ^ ((1 : ℝ)/6))
  let c21 := b * (2 + (2:ℝ) ^ ((2 : ℝ)/3) / (n:ℝ) ^ ((1:ℝ)/6))
  let c30 := b * ((8 / Real.pi) ^ ((1 : ℝ)/6) / (n:ℝ) ^ ((1:ℝ)/3))
  let c31 := b * (2 / Real.sqrt n)
  let c4 := min (u^2 / (θ^2 * Real.sqrt n))
    ((2 * u^3 + v^3 / Real.sqrt n) / (θ^3 * n))
  0.1393 + 2.3356 * s^3 + (c20 + c21*s)*u^2 + (c30 + c31*s)*v^2 + c4

def claim_1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (l : E →ₗ[ℝ] ℝ) (θ A : ℝ),
    0 < θ → 0 < A → (∀ x, ‖x‖ ≤ θ → |f x - l x| ≤ A / 2 * ‖x‖^2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ}, 0 < n → ∀ (Y : Fin (n+1) → Ω → E),
    iIndepFun Y P → (∀ i, IdentDistrib (Y i) (Y 0) P P) →
    let X := Y 0
    Integrable X P → (∫ ω, X ω ∂P) = 0 →
    Integrable (fun ω => ‖X ω‖^2) P → Integrable (fun ω => ‖X ω‖^3) P →
    Integrable (fun ω => l (X ω) ^ 2) P → Integrable (fun ω => |l (X ω)|^3) P →
    let avg := fun ω => (n : ℝ)⁻¹ • ∑ i : Fin n, Y i.succ ω
    let σ := Real.sqrt (∫ ω, (l (X ω))^2 ∂P)
    0 < σ → AEMeasurable (fun ω => f (avg ω)) P →
    let ν₂ := Real.sqrt (∫ ω, ‖X ω‖^2 ∂P)
    let ν₃ := (∫ ω, ‖X ω‖^3 ∂P) ^ ((1:ℝ)/3)
    let s := (∫ ω, |l (X ω)|^3 ∂P) ^ ((1:ℝ)/3) / σ
    ∀ z : ℝ, |P.real {ω | f (avg ω) / (σ / Real.sqrt n) ≤ z} -
      cdf (gaussianReal 0 1) z| ≤ rate n θ A σ ν₂ ν₃ s / Real.sqrt n

end Audit.A4535s10
