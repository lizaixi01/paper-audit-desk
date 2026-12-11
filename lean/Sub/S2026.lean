import Mathlib
import Audit.A1958

set_option autoImplicit false

namespace Sub.S2026

theorem solution : ¬ Audit.A1958.claim_1 := by
  intro h
  have hk0 : padicValNat 2 (7 - 1) = 1 := by
    rw [Nat.padicValNat_def]
    apply le_antisymm
    · by_contra hc
      push_neg at hc
      have hdvd : (2 : ℕ) ^ 2 ∣ (7 - 1) :=
        (Nat.pow_dvd_iff_le_multiplicity (by norm_num) (by norm_num)).mpr (by omega)
      norm_num at hdvd
    · have hdvd : (2 : ℕ) ^ 1 ∣ (7 - 1) := by norm_num
      exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) (by norm_num)).mp hdvd
  have hu : IsUnit ((7 : ℕ) : ZMod (2 ^ 3)) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by norm_num : 0 < 3)]
    exact Nat.coprime_two_right.mpr ⟨3, rfl⟩
  have hsq : ((7 : ℕ) : ZMod (2 ^ 3)) ^ 2 = 1 := by decide
  have hpow : hu.unit ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu.unit_spec]
    exact hsq
  have hdvd : orderOf hu.unit ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hspec := h 7 3 3 ⟨7, 1, by norm_num, ⟨3, rfl⟩, by norm_num, by norm_num⟩
    (by norm_num) ⟨1, rfl⟩ (by norm_num) (by norm_num)
  have hord : orderOf hu.unit =
      (if 1 ≤ 3 ∧ 3 ≤ padicValNat 2 (7 - 1) then 1 else 2 ^ (3 - padicValNat 2 (7 - 1))) := hspec
  simp [hk0] at hord
  rw [hord] at hdvd
  norm_num at hdvd

end Sub.S2026
