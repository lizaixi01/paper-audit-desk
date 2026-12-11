import Mathlib
import Audit.A1634

set_option autoImplicit false

namespace Sub.S2068

theorem solution : Audit.A1634.claim_7 := by
  intro m₁ m₂ a _hm₁ _hm₂ h12 ha1 ha2 ha12 _ha
  have key : ∀ (m t : ℕ) (hc : Nat.Coprime a m),
      ((ZMod.unitOfCoprime a hc) ^ t = 1 ↔ a ^ t ≡ 1 [MOD m]) := by
    intro m t hc
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
      ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  apply Nat.dvd_antisymm
  · -- order modulo m₁*m₂ divides lcm: a^lcm ≡ 1 modulo each factor, hence modulo product
    rw [orderOf_dvd_iff_pow_eq_one, key (m₁ * m₂) _ ha12,
      ← Nat.modEq_and_modEq_iff_modEq_mul h12]
    constructor
    · rw [← key m₁ _ ha1]
      exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
    · rw [← key m₂ _ ha2]
      exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  · -- each factor order divides order modulo m₁*m₂, hence their lcm does
    rw [Nat.lcm_dvd_iff]
    constructor
    · rw [orderOf_dvd_iff_pow_eq_one, key m₁ _ ha1]
      have hpow : a ^ orderOf (ZMod.unitOfCoprime a ha12) ≡ 1 [MOD m₁ * m₂] :=
        (key (m₁ * m₂) _ ha12).mp (pow_orderOf_eq_one _)
      exact hpow.of_dvd (dvd_mul_right m₁ m₂)
    · rw [orderOf_dvd_iff_pow_eq_one, key m₂ _ ha2]
      have hpow : a ^ orderOf (ZMod.unitOfCoprime a ha12) ≡ 1 [MOD m₁ * m₂] :=
        (key (m₁ * m₂) _ ha12).mp (pow_orderOf_eq_one _)
      exact hpow.of_dvd (dvd_mul_left m₂ m₁)

end Sub.S2068
