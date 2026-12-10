import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S1700

theorem solution : Audit.A1636.claim_3 := by
  intro n ℓ hn hℓ
  simp only [Audit.A1636.decLen]
  constructor
  · intro h
    subst ℓ
    constructor
    · rw [← Nat.lt_digits_length_iff (by norm_num : 1 < 10) n]
      omega
    · exact (Nat.digits_length_le_iff (by norm_num : 1 < 10) n).mp le_rfl
  · intro h
    have h1 : ℓ - 1 < (Nat.digits 10 n).length := by
      rw [Nat.lt_digits_length_iff (by norm_num : 1 < 10) n]
      exact h.1
    have h2 : (Nat.digits 10 n).length ≤ ℓ := by
      rw [Nat.digits_length_le_iff (by norm_num : 1 < 10) n]
      exact h.2
    omega

end Sub.S1700
