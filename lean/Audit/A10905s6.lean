import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s6

def claim_1 : Prop :=
  ∀ (d m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin m → ℝ) (α R : ℝ),
  0 < α → 0 < R →
  (∀ i, 0 ≤ β i ∧ Differentiable ℝ (c i) ∧
    ∀ x y, ‖gradient (c i) x - gradient (c i) y‖ ≤ β i * ‖x - y‖) →
  (∀ x, (∀ i, c i x = 0) → ∀ a : EuclideanSpace ℝ (Fin m),
    α * ‖a‖ ≤ ‖∑ i, a i • gradient (c i) x‖) →
  (∑ i, (β i) ^ 2 / α ^ 2) = 1 / R ^ 2 →
  ∀ w w₀, (∀ i, c i w = 0) → (∀ i, c i w₀ = 0) →
  ∀ v : EuclideanSpace ℝ (Fin d),
    (∀ i, inner ℝ (gradient (c i) w) v = 0) → ‖v‖ = 1 →
    ‖(Submodule.span ℝ (Set.range (fun i => gradient (c i) w₀))).starProjection v‖ ≤
      ‖w - w₀‖ / R

end Audit.A10905s6
