import Audit.A3306
import Audit.A3306s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s63

open scoped PowerSeries

theorem cubic_den :
    Audit.A3306.denL 3 Audit.A3306.unrestrictedL = Audit.A3306s63.cubicSeries := by
  ext k
  rw [Audit.A3306.denL, Audit.A3306s63.cubicSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, Audit.A3306.acceptL, Audit.A3306.unrestrictedL,
    if_pos (Or.inr rfl), Int.cast_one, one_div]

theorem exponential_den :
    Audit.A3306.baseHL 1 = Audit.A3306s63.exponentialSeries := by
  ext k
  rw [Audit.A3306.baseHL, Audit.A3306s63.exponentialSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, if_pos (Nat.one_dvd k), one_div]

theorem cubic_number (n : ℕ) :
    Audit.A3306.W n = Audit.A3306s63.cubicEulerNumber n := by
  unfold Audit.A3306.W Audit.A3306.fullL Audit.A3306.intL Audit.A3306.valL
    Audit.A3306.coeffL Audit.A3306s63.cubicEulerNumber
  rw [cubic_den]
  by_cases h : 3 ∣ n
  · rw [if_pos h, if_pos (Nat.dvd_iff_mod_eq_zero.mp h)]
  · rw [if_neg h, if_neg (fun hmod => h (Nat.dvd_iff_mod_eq_zero.mpr hmod))]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3306.claim_63 ↔ Audit.A3306s63.claim_1 := by
  unfold Audit.A3306.claim_63 Audit.A3306s63.claim_1 Audit.A3306.highL
  constructor
  · intro h n
    have he := h n
    rw [cubic_number n, exponential_den, pow_one] at he
    exact he
  · intro h n
    rw [cubic_number n, exponential_den, pow_one]
    exact h n

end Sub.S3306s63
