import Mathlib
import Audit.A3679

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6162

theorem solution : Audit.A3679.claim_31 := by
  intro d F g L w x y hF hs
  let r := max ‖x - w‖ ‖y - w‖
  have hL := hs.1
  refine ⟨‖g w‖ + L * r, by unfold r; positivity, le_rfl, ?_, ?_⟩
  · exact add_le_add_right (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))) hL) _
  · have bound (z) (hz : z ∈ Metric.closedBall w r) :
        ‖innerSL ℝ (g z)‖ ≤ ‖g w‖ + L * r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [innerSL_apply_norm, add_comm]
      exact (norm_le_norm_sub_add (g z) (g w)).trans
        (add_le_add_left ((hs.2 w z).trans (mul_le_mul_of_nonneg_left hz hL)) _)
    have hx : x ∈ Metric.closedBall w r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_max_left _ _
    have hy : y ∈ Metric.closedBall w r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_max_right _ _
    have diff := (convex_closedBall w r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := F) (f' := fun z => innerSL ℝ (g z))
      (fun z _ => (hF z).hasFDerivWithinAt) bound hx hy
    exact sub_le_iff_le_add'.mp ((Real.le_norm_self _).trans diff)

end Sub.S6162
