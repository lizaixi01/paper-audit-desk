import Mathlib
import Audit.A3728

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7386

theorem solution : Audit.A3728.claim_31 := by
  intro d F g L w x y hF hS
  refine ⟨‖g w‖+L*max ‖x-w‖ ‖y-w‖, ?_, le_rfl, ?_, ?_⟩
  · exact add_nonneg (norm_nonneg _)
      (mul_nonneg hS.1 (le_trans (norm_nonneg _) (le_max_left _ _)))
  · have hmax : max ‖x-w‖ ‖y-w‖ ≤ ‖x-w‖+‖y-w‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hmax hS.1]
  · have hL : 0 ≤ L := hS.1
    have hlip : ∀ a b, ‖g b - g a‖ ≤ L*‖b-a‖ := hS.2
    have hmemx : x ∈ Metric.closedBall w (max ‖x-w‖ ‖y-w‖) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_max_left _ _
    have hmemy : y ∈ Metric.closedBall w (max ‖x-w‖ ‖y-w‖) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_max_right _ _
    have hbound : ∀ z ∈ Metric.closedBall w (max ‖x-w‖ ‖y-w‖),
        ‖innerSL ℝ (g z)‖ ≤ ‖g w‖+L*max ‖x-w‖ ‖y-w‖ := by
      intro z hz
      rw [innerSL_apply_norm]
      have hzw : ‖z-w‖ ≤ max ‖x-w‖ ‖y-w‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      calc ‖g z‖ ≤ ‖g w‖ + ‖g z - g w‖ := by
            have h := norm_add_le (g w) (g z - g w)
            rwa [show g w + (g z - g w) = g z from by abel] at h
        _ ≤ ‖g w‖ + L*‖z-w‖ := by linarith [hlip w z]
        _ ≤ ‖g w‖ + L*max ‖x-w‖ ‖y-w‖ :=
            by linarith [mul_le_mul_of_nonneg_left hzw hL]
    have hmv : ‖F y - F x‖ ≤ (‖g w‖+L*max ‖x-w‖ ‖y-w‖) * ‖y - x‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := F) (f' := fun z => innerSL ℝ (g z)) (C := ‖g w‖+L*max ‖x-w‖ ‖y-w‖)
        (s := Metric.closedBall w (max ‖x-w‖ ‖y-w‖))
        (fun z _ => (hF z).hasFDerivWithinAt) hbound
        (convex_closedBall _ _) hmemx hmemy
    have hmv' : |F y - F x| ≤ (‖g w‖+L*max ‖x-w‖ ‖y-w‖) * ‖y - x‖ := by
      simpa using hmv
    linarith [le_abs_self (F y - F x)]

end Sub.S7386
