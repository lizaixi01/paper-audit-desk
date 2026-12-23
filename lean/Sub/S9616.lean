import Mathlib
import Audit.A8955

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9616

theorem prove_claim_1 : Audit.A8955.claim_1 := by
  intro N S x xS xSp hx hS hSp
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (x := x) (s := (S : Set (EuclideanSpace ℝ (Fin N)))) hS
    have hd : dist x xS = ‖xSp‖ := by rw [hx, dist_eq_norm, add_sub_cancel_left]
    rwa [hd] at h
  · rw [Metric.le_infDist ⟨xS, hS⟩]
    intro y hy
    have hmem : xS - y ∈ S := S.sub_mem hS hy
    have hortho : inner ℝ xSp (xS - y) = 0 := by
      have h := S.inner_right_of_mem_orthogonal hmem hSp
      rw [real_inner_comm] at h; exact h
    have hdecomp : x - y = xSp + (xS - y) := by rw [hx]; abel
    have hpyth : ‖x - y‖ ^ 2 = ‖xSp‖ ^ 2 + ‖xS - y‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, hortho]; ring
    have hnn : ‖xSp‖ ≤ ‖x - y‖ := by
      have h1 : ‖xSp‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _)
      exact abs_le_of_sq_le_sq' h1 (norm_nonneg _) |>.2
    simpa [dist_eq_norm] using hnn

end Sub.S9616
