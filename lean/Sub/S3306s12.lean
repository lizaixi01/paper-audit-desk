import Mathlib
import Audit.A3306
import Audit.A3306s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s12

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3306.claim_12 ↔ Audit.A3306s12.claim_1 := by
  have bound : ∀ j : ℕ, j ≤ 2 ↔ j = 0 ∨ j = 1 ∨ j = 2 := by
    intro j
    constructor
    · intro h
      rcases eq_or_lt_of_le h with he | hl
      · exact Or.inr (Or.inr he)
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hl) with he | hl
      · exact Or.inr (Or.inl he)
      exact Or.inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl))
    · rintro (he | he | he)
      · rw [he]
        exact Nat.zero_le _
      · rw [he]
        exact Nat.le_succ _
      · rw [he]
  unfold Audit.A3306.claim_12 Audit.A3306s12.claim_1
  constructor
  · intro h l hl
    obtain ⟨N, hN⟩ := h l hl
    exact ⟨N, fun n hn k j hj => hN n hn k j ((bound j).mpr hj)⟩
  · intro h l hl
    obtain ⟨N, hN⟩ := h l hl
    exact ⟨N, fun n hn k j hj => hN n hn k j ((bound j).mp hj)⟩

end Sub.S3306s12
