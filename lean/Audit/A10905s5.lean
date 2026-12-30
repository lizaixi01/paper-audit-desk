import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s5

def claim_1 : Prop :=
  ∀ (d m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : Fin m → ℝ) (α R : ℝ),
    let feasible := fun x => ∀ i, c i x = 0
    (∀ i, 0 ≤ β i) →
    (∀ i x, HasGradientAt (c i) (g i x) x) →
    (∀ i x y, ‖g i x - g i y‖ ≤ β i * ‖x - y‖) →
    0 < α →
    (∀ x, feasible x → ∀ a : EuclideanSpace ℝ (Fin m),
      α * ‖a‖ ≤ ‖∑ i, a i • g i x‖) →
    0 < R →
    (∑ i, (β i) ^ 2 / α ^ 2) = 1 / R ^ 2 →
    ∀ w w₀, feasible w → feasible w₀ →
      let N := Submodule.span ℝ (Set.range fun i => g i w₀)
      let v := w - w₀
      let n := N.starProjection v
      ‖n‖ ≤ 1 / (2 * R) * ‖v‖ ^ 2 ∧
        (‖v‖ < R → ‖n‖ ≤ ‖v - n‖ ^ 2 / R)

end Audit.A10905s5
