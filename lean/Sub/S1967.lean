import Mathlib
import Audit.A1639

set_option autoImplicit false

namespace Sub.S1967

theorem solution : Audit.A1639.claim_3 := by
  intro B b hb k hk1 hkb
  have hbpos : 0 < b := by omega
  have hbB : (Nat.totient b : ℝ) ≤ B := hb
  have hgpos : 0 < Nat.gcd k b := Nat.gcd_pos_of_pos_left b (by omega)
  have hk_eq : Nat.gcd k b * (k / Nat.gcd k b) = k :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left k b)
  have hb_eq : Nat.gcd k b * (b / Nat.gcd k b) = b :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right k b)
  have hdiv : b / Nat.gcd k b ∣ b :=
    ⟨Nat.gcd k b, by rw [mul_comm (b / Nat.gcd k b) (Nat.gcd k b), hb_eq]⟩
  have htot_le : Nat.totient (b / Nat.gcd k b) ≤ Nat.totient b :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hbpos) (Nat.totient_dvd_of_dvd hdiv)
  have hb'B : b / Nat.gcd k b ∈ Audit.A1639.psiSet B :=
    le_trans (by exact_mod_cast htot_le) hbB
  have ha1 : 1 ≤ k / Nat.gcd k b := by
    rcases Nat.eq_zero_or_pos (k / Nat.gcd k b) with h | h
    · exfalso
      rw [h, mul_zero] at hk_eq
      omega
    · omega
  have hab' : k / Nat.gcd k b ≤ b / Nat.gcd k b := Nat.div_le_div_right hkb
  have hcop : Nat.Coprime (k / Nat.gcd k b) (b / Nat.gcd k b) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hg_ne : (Nat.gcd k b : ℚ) ≠ 0 := by
    exact_mod_cast hgpos.ne'
  have hk_cast : (k : ℚ) = (Nat.gcd k b : ℚ) * ((k / Nat.gcd k b : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, hk_eq]
  have hb_cast : (b : ℚ) = (Nat.gcd k b : ℚ) * ((b / Nat.gcd k b : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, hb_eq]
  have hq : (k : ℚ) / (b : ℚ) =
      ((k / Nat.gcd k b : ℕ) : ℚ) / ((b / Nat.gcd k b : ℕ) : ℚ) := by
    rw [hk_cast, hb_cast, mul_div_mul_left _ _ hg_ne]
  show ∃ bb aa : ℕ, bb ∈ Audit.A1639.psiSet B ∧ 1 ≤ aa ∧ aa ≤ bb ∧
    Nat.Coprime aa bb ∧ (k : ℚ) / (b : ℚ) = (aa : ℚ) / (bb : ℚ)
  exact ⟨b / Nat.gcd k b, k / Nat.gcd k b, hb'B, ha1, hab', hcop, hq⟩

end Sub.S1967
