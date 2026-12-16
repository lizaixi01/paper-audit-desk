import Audit.A2394

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5213

open Audit.A2394

theorem prove_claim_2 : Audit.A2394.claim_2 := by
  have hshift (x : ℝ) (s t : ℕ) :
      printedPolynomial x ((s : ℝ) - 1) ((t : ℝ) + 1) -
          printedPolynomial x s t = (2 * x + 3) * ((s : ℝ) - t - 1) := by
    unfold printedPolynomial
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x n _
    unfold printedPolynomial
    ring
  · intro x n s t _ _ _ _
    exact hshift x s t
  · intro x n s t _ _ hst _ hx
    have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    have hpos : 0 < 2 * x + 3 := by linarith
    have hneg : (s : ℝ) - t - 1 < 0 := by linarith
    apply sub_lt_zero.mp
    rw [hshift]
    exact mul_neg_of_pos_of_neg hpos hneg

end Sub.S5213
