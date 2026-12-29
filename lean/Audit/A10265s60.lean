import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s60

noncomputable def claim1_h (N_l : ℕ) (tau a : ℝ) : ℝ :=
  (1 / tau) * a ^ (2 * N_l - 4)

noncomputable def claim1_g (N_l : ℕ) (tau s a : ℝ) : ℝ :=
  (2 / tau) * a ^ (2 * N_l - 4) - (1 / tau) * s * a ^ (N_l - 3)

noncomputable def claim1_hessian (N_l : ℕ) (tau s a : ℝ) :
    Matrix (Fin (N_l - 1)) (Fin (N_l - 1)) ℝ :=
  fun i j => if i = j then claim1_h N_l tau a else claim1_g N_l tau s a

noncomputable def claim1_ones (N_l : ℕ) : Fin (N_l - 1) → ℝ :=
  fun _ => 1

noncomputable def claim1_lambda (N_l : ℕ) (tau s a : ℝ) : ℝ :=
  (2 * (N_l : ℝ) - 3) * (1 / tau) * a ^ (2 * N_l - 4)
    - ((N_l : ℝ) - 2) * (1 / tau) * s * a ^ (N_l - 3)

def claim_1 : Prop :=
  ∀ (N_l : ℕ), 3 ≤ N_l →
  ∀ (tau s a : ℝ), 0 < tau → 0 ≤ s →
    claim1_ones N_l ≠ 0 ∧
      Matrix.mulVec (claim1_hessian N_l tau s a) (claim1_ones N_l)
        = claim1_lambda N_l tau s a • claim1_ones N_l ∧
      claim1_lambda N_l tau s a
        = claim1_h N_l tau a + ((N_l : ℝ) - 2) * claim1_g N_l tau s a

end Audit.A10265s60
