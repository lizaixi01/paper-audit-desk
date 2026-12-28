import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s36

noncomputable def weightedExpectation (N : ℕ) (p : Fin N → ℝ) (X : Fin N → ℝ) : ℝ :=
  ∑ k, p k * X k

noncomputable def globalObjective (N d : ℕ) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  weightedExpectation N p (fun k => F k w)

def claim_1 : Prop :=
  ∀ (N d : ℕ) (p : Fin N → ℝ) (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)),
    (∀ k, 0 ≤ p k) →
    (∑ k, p k) = 1 →
    (∀ k, DifferentiableAt ℝ (F k) w) →
    weightedExpectation N p
        (fun k => ‖gradient (F k) w - gradient (globalObjective N d p F) w‖ ^ 2) =
      weightedExpectation N p (fun k => ‖gradient (F k) w‖ ^ 2) -
        ‖gradient (globalObjective N d p F) w‖ ^ 2

end Audit.A3728s36
