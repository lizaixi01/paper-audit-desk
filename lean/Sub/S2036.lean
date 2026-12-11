import Mathlib
import Audit.A1634

set_option autoImplicit false

namespace Sub.S2036

open Polynomial

theorem solution : Audit.A1634.claim_3 := by
  intro K _ _ r m n hr hm hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hm hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiv : r ∣ m * r ^ (k + 1) := ⟨m * r ^ k, by rw [pow_succ]; ring⟩
    have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic hr hdiv K
    rw [Polynomial.expand_eq_comp_X_pow] at hexp
    have hidx : m * r ^ (k + 1 + 1) = (m * r ^ (k + 1)) * r := by
      rw [pow_succ]; ring
    rw [hidx, ← hexp, ih, Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ']

end Sub.S2036
