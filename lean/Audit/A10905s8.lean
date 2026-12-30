import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s8

def claim_1 : Prop :=
  ∀ (d m : ℕ),
  let E := EuclideanSpace ℝ (Fin d)
  ∀ (c : Fin m → E → ℝ) (g : Fin m → E → E) (β : Fin m → ℝ) (α : ℝ),
  let W := fun x : E => ∀ i, c i x = 0
  0 < α →
  (∀ i, 0 ≤ β i) →
  (∀ i x, HasFDerivAt (c i) (innerSL ℝ (g i x)) x) →
  (∀ i x y, ‖g i x - g i y‖ ≤ β i * ‖x - y‖) →
  (∀ x, W x → ∀ a : EuclideanSpace ℝ (Fin m),
    α * ‖a‖ ≤ ‖∑ i, a i • g i x‖) →
  let invR := Real.sqrt (∑ i, (β i) ^ 2 / α ^ 2)
  ∀ w₀ : E, W w₀ →
  let T := fun z : E => ∀ i, inner ℝ (g i w₀) z = 0
  ∀ (η : ℝ) (v : E), 0 ≤ η → ‖v‖ = 1 →
  ∀ p : E, T p → (∀ z, T z → ‖v - p‖ ≤ ‖v - z‖) →
  let w₁ := w₀ + η • v
  let w₂ := w₀ + η • p
  ∀ u : E, W u → (∀ z, W z → ‖w₁ - u‖ ≤ ‖w₁ - z‖) →
  ‖u - w₂‖ ≤ 4 * η ^ 2 * invR

end Audit.A10905s8
