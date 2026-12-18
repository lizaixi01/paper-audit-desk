import Audit.A4832
import Audit.A4832s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6847

theorem solution : Audit.A4832.claim_29 ↔ Audit.A4832s29.claim_1 := by
  constructor
  · intro h t l hodd _
    have hp := h (2 ^ t * l) t l hodd rfl
    cases t with
    | zero =>
      simp [Audit.A4832.propPair, Audit.A4832.propIndex] at hp
    | succ m =>
      refine ⟨2 ^ m, Nat.pos_of_ne_zero (pow_ne_zero m (by decide)), ?_⟩
      rw [pow_succ']
      ring
  · intro h n t l hodd _
    have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hodd)
    obtain ⟨k, _, heq⟩ := h t l hodd hl
    cases t with
    | zero =>
      have h1 : 2 * k * l = 1 * l := by
        calc 2 * k * l = 2 * l * k := by ring
          _ = 2 ^ 0 * l := heq
          _ = 1 * l := by simp
      have h2 : 2 * k = 1 := Nat.eq_of_mul_eq_mul_right hl h1
      omega
    | succ m =>
      rfl

end Sub.S6847
