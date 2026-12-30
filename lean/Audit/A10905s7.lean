import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s7

open scoped InnerProductSpace

def claim_1 : Prop :=
  ∀ (d m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin m → ℝ) (α R : ℝ),
  let E := EuclideanSpace ℝ (Fin d)
  let feasible := fun x : E => ∀ i, c i x = 0
  let normal := fun x : E => Submodule.span ℝ (Set.range (fun i => gradient (c i) x))
  0 < α → 0 < R →
  (∀ i, 0 ≤ β i ∧ Differentiable ℝ (c i) ∧
    ∀ x y : E, ‖gradient (c i) x - gradient (c i) y‖ ≤ β i * ‖x - y‖) →
  (∀ x : E, feasible x → ∀ a : EuclideanSpace ℝ (Fin m),
    α * ‖a‖ ≤ ‖∑ i, a i • gradient (c i) x‖) →
  (∑ i, (β i) ^ 2 / α ^ 2) = 1 / R ^ 2 →
  ∀ w w₀ : E, feasible w → feasible w₀ →
  ∀ v : E, v ∈ normal w → ‖v‖ = 1 →
    ‖(normal w₀)ᗮ.orthogonalProjectionOnto v‖ ≤ ‖w - w₀‖ / R

end Audit.A10905s7
