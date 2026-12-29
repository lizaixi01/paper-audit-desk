import Mathlib
import Audit.A10265
import Audit.A10265s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s20

open Audit.A10265 Audit.A10265s20

theorem mirrored (τ s x y : ℝ) : times τ s x y = -times τ s y x := by
  unfold times
  rw [show y * (s - x) / (x * (s - y)) = (x * (s - y) / (y * (s - x)))⁻¹ from
    (inv_div _ _).symm, Real.log_inv, mul_neg]

theorem recovered (τ s x y : ℝ) (hτ : 0 < τ) (hx : 0 < x)
    (hxy : x < y) (hy : y < s) : learnt τ s x (times τ s x y) = y := by
  have hs := hx.trans (hxy.trans hy)
  have h₁ := sub_pos.mpr (hxy.trans hy)
  have h₂ := sub_pos.mpr hy
  have hp := hx.trans hxy
  let r := y * (s - x) / (x * (s - y))
  have hr : 0 < r := div_pos (mul_pos hp h₁) (mul_pos hx h₂)
  have el : Real.exp (2 * s * times τ s x y / τ) = r := by
    change Real.exp (2 * s * (τ / (2 * s) * Real.log r) / τ) = r
    rw [show 2 * s * (τ / (2 * s) * Real.log r) / τ = Real.log r by field_simp]
    exact Real.exp_log hr
  have den : r - 1 + s / x = s * (s - x) / (x * (s-y)) := by
    dsimp [r]
    field_simp
    ring
  unfold learnt
  rw [el,den]
  dsimp [r]
  field_simp

theorem solution : Audit.A10265.claim_20 ↔ Audit.A10265s20.claim_1 := by
  constructor
  · intro h r s x y hr hs hx hxs hy hys
    let τ := tauOfRate r
    have hτ : 0 < τ := inv_pos.mpr hr
    have inc : ∀ a b, 0 < a → a < b → b < s → modeTravelTime τ s a b = times τ s a b := by
      intro a b ha hab hb
      simpa only [modeTravelTime,one_div] using (h τ s a b hτ ha hab hb).1
    change modeTravelTime τ s x y = times τ s x y
    rcases lt_trichotomy x y with hxy | he | hyx
    · exact inc x y hx hxy hys
    · subst y
      have ht := mirrored τ s x x
      rw [show times τ s x x = 0 by linarith]
      simp [modeTravelTime]
    · rw [mirrored, ← inc y x hy hyx hxs]
      unfold modeTravelTime
      rw [intervalIntegral.integral_symm x y, mul_neg, neg_neg]
  · intro h τ s x y hτ hx hxy hy
    have hp := hx.trans hxy
    have ht := h τ⁻¹ s x y (inv_pos.mpr hτ) (hp.trans hy) hx (hxy.trans hy) hp hy
    refine ⟨?_, recovered τ s x y hτ hx hxy hy⟩
    simpa only [tauOfRate,inv_inv,modeTravelTime,one_div,times] using ht

end Sub.S10265s20
