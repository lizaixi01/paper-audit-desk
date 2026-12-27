import Mathlib
import Audit.A3837
import Audit.A3837s55

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3837s55

open Audit.A3837
open Audit.A3837s55

private theorem gg (p D : ℝ) : (fun t => g_A1 D p t) = testG p D := by
  funext t
  unfold g_A1 testG compK rootL
  rw [add_sub_cancel_right]
  rfl

private theorem dg (p D x : ℝ) :
    gDeriv_A1 D p x = compK p D / compK p x *
      (p/x-(x*p+1)*Real.log (x*p+1)/x^2) -
      compK p (D+1) / compK p (x+1) *
       (p/(x+1)-((x+1)*p+1)*Real.log ((x+1)*p+1)/(x+1)^2) := by
  unfold gDeriv_A1 compK
  rw [add_sub_cancel_right, add_sub_cancel_right]
  rfl

private theorem ep (p x : ℝ) (hp : 0 < p) (hx : 0 < x)
    (h : ∀ y : ℝ, 0 < y → 0 < (y+1)*Real.log (y+1)-y ∧
     Real.log (1/(y+1)) < 1/(y+1)-1) : 0 < logExpr_A1 p x := by
  have h' := (h (x*p) (mul_pos hx hp)).1
  unfold logExpr_A1
  rw [sub_pos, div_lt_div_iff₀ hx (sq_pos_of_pos hx)]
  convert mul_lt_mul_of_pos_right (sub_pos.mp h') hx using 1
  ring

theorem solution : Audit.A3837.claim_55 ↔ Audit.A3837s55.claim_1 := by
  unfold Audit.A3837.claim_55 Audit.A3837s55.claim_1
  simp only [gg, dg]
  constructor
  · rintro ⟨h, j, k⟩
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · intro p x hp hx
      exact ⟨ep p x hp hx j, ep p (x+1) hp (by linarith) j⟩
    · intro y hy
      exact ⟨(j y hy).1, (j y hy).2, iff_of_true (j y hy).1 (j y hy).2⟩
    · intro y hy
      obtain ⟨a,b,c,d⟩ := k y hy
      exact ⟨a, b, b.trans c, le_trans d (b.trans c).symm.le⟩
    · simp [h_A1]
  · rintro ⟨h, _, j, k, _⟩
    refine ⟨h, fun y hy => ⟨(j y hy).1, (j y hy).2.1⟩, ?_⟩
    intro y hy
    obtain ⟨a,b,c,d⟩ := k y hy
    exact ⟨a,b,b.symm.trans c,le_trans d c.le⟩

end Sub.S3837s55
