import Mathlib
import Audit.A5891
import Audit.A5891s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5946

theorem solution : Audit.A5891.claim_16 ↔ Audit.A5891s16.claim_1 := by
  constructor
  · intro h k l s m _ _
    obtain ⟨C,t,H⟩ := h m ((k+l)*s*m)
    refine ⟨(C : ℝ)+1,t,by positivity,?_⟩
    intro n hn
    by_cases hm : m = 0
    · simp only [hm, Nat.cast_zero, zero_mul]
      positivity
    have hK : (k+l)*s ≤ (k+l)*s*m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)
    have hN : m * (n + (k+l)*s)^((k+l)*s*m) ≤ (C+1)*n^t := by
      refine le_trans ?_ (le_trans (H n hn) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hN
  · intro h m K
    obtain ⟨C,t,_,H⟩ := h K 0 1 1 (Nat.zero_le _) (by decide)
    refine ⟨m * ⌈C⌉₊,t,?_⟩
    intro n hn
    have hR : ((K : ℝ)+n)^K ≤ (⌈C⌉₊ : ℝ) * (n : ℝ)^t := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
      simpa [add_comm] using H n hn
    rw [mul_assoc]
    exact Nat.mul_le_mul_left m (by exact_mod_cast hR)

end Sub.S5946
