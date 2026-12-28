import Mathlib
import Audit.A3619
import Audit.A3619s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s1

open Audit.A3619 Audit.A3619s1

theorem solution : Audit.A3619.claim_1 ↔ Audit.A3619s1.claim_1 := by
  have agree (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (ne : X.Nonempty)
      (cl : IsClosed X) (cv : Convex ℝ X) (x : EuclideanSpace ℝ (Fin n)) :
      euclideanProjection X x = proj n X ne cl cv x := by
    let y := proj n X ne cl cv x
    have hy : y ∈ X := proj_mem n X ne cl cv x
    have sy : ‖x - y‖ = ⨅ w : X, ‖x - (w : EuclideanSpace ℝ (Fin n))‖ :=
      proj_spec n X ne cl cv x
    have my : ∀ w ∈ X, ‖x - y‖ ≤ ‖x - w‖ := by
      intro w hw
      rw [sy]
      exact ciInf_le ⟨0, by rintro _ ⟨u,rfl⟩; exact norm_nonneg _⟩ (⟨w,hw⟩ : X)
    have ex : ∃ z ∈ X, ∀ w ∈ X, ‖x - z‖ ≤ ‖x - w‖ := ⟨y,hy,my⟩
    rw [euclideanProjection, dif_pos ex]
    let z := Classical.choose ex
    have hz : z ∈ X := (Classical.choose_spec ex).1
    have sz := (le_antisymm ((Classical.choose_spec ex).2 y hy) (my z hz)).trans sy
    have a := (norm_eq_iInf_iff_real_inner_le_zero cv hy).mp sy z hz
    have b := (norm_eq_iInf_iff_real_inner_le_zero cv hz).mp sz y hy
    have e : inner ℝ (z - y) (z - y) ≤ 0 := by
      calc
        _ = inner ℝ (x - y) (z - y) + inner ℝ (x - z) (y - z) := by
          simp only [inner_sub_left, inner_sub_right]
          ring
        _ ≤ 0 := add_nonpos a b
    rw [real_inner_self_eq_norm_sq] at e
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z - y)]))
  constructor
  · intro h n X ne cl cv x y hy
    rw [agree n X ne cl cv]
    exact h n X ne cl cv x y hy
  · intro h n X ne cl cv x y hy
    rw [← agree n X ne cl cv]
    exact h n X ne cl cv x y hy

end Sub.S3619s1
