import Mathlib
import Audit.A2495
import Audit.A2495s12

set_option autoImplicit false

namespace Sub.S2495s12

theorem solution : Audit.A2495.claim_12 ↔ Audit.A2495s12.claim_1 := by
  have hgcd_eq : ∀ m : ℕ, Int.gcd 11 ((3 : ℤ) ^ m - 1) = Nat.gcd 11 (3 ^ m - 1) := by
    intro m
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
    have heq : ((3 ^ m - 1 : ℕ) : ℤ) = (3 : ℤ) ^ m - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    rw [← heq]
    rfl
  have hkey : ∀ m : ℕ, ((m : ℤ) ≡ 0 [ZMOD 5]) ↔ 5 ∣ m := by
    intro m
    constructor
    · intro h
      have hmod : (m : ℤ) % 5 = 0 := h
      omega
    · intro h
      obtain ⟨k, hk⟩ := h
      have hm_eq : (m : ℤ) = 5 * (k : ℤ) := by
        rw [hk, Nat.cast_mul, Nat.cast_ofNat]
      have hmod : (m : ℤ) % 5 = 0 := by omega
      exact hmod
  unfold Audit.A2495.claim_12 Audit.A2495s12.claim_1
  constructor
  · intro h m hm
    rw [hgcd_eq]
    apply h
    intro hd
    apply hm
    exact (hkey m).mpr hd
  · intro h m hm
    rw [← hgcd_eq]
    apply h
    intro hd
    apply hm
    exact (hkey m).mp hd

end Sub.S2495s12
