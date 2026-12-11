import Mathlib
import Audit.A1634
import Audit.A1958

set_option autoImplicit false

namespace Sub.S1963

theorem solution : Audit.A1634.claim_8 ↔ Audit.A1958.claim_1 := by
  unfold Audit.A1634.claim_8 Audit.A1958.claim_1
  constructor
  · intro h q p k hqpow hp hop hdiv k₀ hkpos hqodd hu
    rcases hqpow with ⟨r, e, hr, hod, he, rfl⟩
    have hqodd' : Odd (r ^ e) := hod.pow
    have hcop : Nat.Coprime (r ^ e) (2 ^ k) :=
      (Nat.coprime_pow_right_iff hkpos _ _).2 (Nat.coprime_two_right.mpr hqodd')
    have hunit : hu.unit = ZMod.unitOfCoprime (r ^ e) hcop := by
      apply Units.ext
      rw [IsUnit.unit_spec, ZMod.coe_unitOfCoprime]
    have h' := h (r ^ e) p r e hr hod he rfl hp hop hdiv k hkpos hcop
    rw [hunit]
    have hk₀ : multiplicity 2 (r ^ e - 1) = k₀ := by
      change multiplicity 2 (r ^ e - 1) = padicValNat 2 (r ^ e - 1)
      simp [Nat.padicValNat_def]
    simp only [Nat.factorization_def _ Nat.prime_two] at h'
    rw [hk₀] at h'
    by_cases hle : k ≤ k₀
    · rw [ite_eq_left ⟨hkpos, hle⟩]
      exact h'.1 hle
    · rw [ite_eq_right (by omega)]
      exact h'.2 (by omega)
  · intro h q p r e hr hod he hq hp hop hdiv k hkpos hcop
    have h' := h q p k ⟨r, e, hr, hod, by omega, hq⟩ hp hop hdiv hkpos
    dsimp only at h'
    have hqodd : Odd q := by
      rw [hq]
      exact hod.pow
    let hu : IsUnit (q : ZMod (2 ^ k)) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < k)]
      exact Nat.coprime_two_right.mpr hqodd
    have hunit : hu.unit = ZMod.unitOfCoprime q hcop := by
      apply Units.ext
      rw [IsUnit.unit_spec, ZMod.coe_unitOfCoprime]
    rw [hunit] at h'
    have hk₀ : multiplicity 2 (q - 1) = (q - 1).factorization 2 := by
      simp [Nat.factorization_def _ Nat.prime_two]
    rw [Nat.padicValNat_def] at h'
    rw [hk₀] at h'
    constructor
    · intro hsmall
      rw [ite_eq_left ⟨hkpos, hsmall⟩] at h'
      exact h'
    · intro hlarge
      rw [ite_eq_right (by omega)] at h'
      exact h'

end Sub.S1963
