import Mathlib
import Audit.A2003

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9355

theorem prove_claim_1 : Audit.A2003.claim_1 := by
  intro B a b ha hab hB
  set g : ℕ := a.gcd b with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  refine ⟨a / g, b / g, Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)) hgpos,
    Nat.div_le_div_right hab, Nat.coprime_div_gcd_div_gcd hgpos, ?_, ?_⟩
  · have hdvd : b / g ∣ b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b)
    have htot : (b / g).totient ≤ b.totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hdvd)
    have htotR : ((b / g).totient : ℝ) ≤ (b.totient : ℝ) := by exact_mod_cast htot
    linarith
  · have hga : g ∣ a := Nat.gcd_dvd_left a b
    have hgb : g ∣ b := Nat.gcd_dvd_right a b
    have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    rw [Nat.cast_div hga hgQ, Nat.cast_div hgb hgQ]
    field_simp

end Sub.S9355
