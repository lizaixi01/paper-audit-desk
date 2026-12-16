import Mathlib
import Audit.A2908
import Audit.A2908s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2908s21

private lemma y2_one_eq_cast (n k : ℕ) :
    Audit.A2908.y2 n k 1 = (Audit.A2908s21.y2seq n k : ℂ) := by
  rw [Audit.A2908.y2_eq_sum n k 1 one_ne_zero]
  unfold Audit.A2908s21.y2seq
  push_cast
  simp only [one_zpow, mul_one]

private lemma T_nk_eq_cast (n k : ℕ) :
    Audit.A2908.T_nk n k = (Audit.A2908s21.Tcent n k : ℂ) := by
  unfold Audit.A2908.T_nk Audit.A2908.F_C Audit.A2908s21.Tcent
  rw [Audit.A2908.egf_coeff_smul]
  push_cast
  congr 1
  have hsub : PowerSeries.C (1 : ℂ) * PowerSeries.exp ℂ +
      PowerSeries.C (1 : ℂ)⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) - 2 =
      (PowerSeries.exp ℂ + PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) + (-2 : PowerSeries ℂ) := by
    simp [sub_eq_add_neg]
  rw [hsub, add_pow, Audit.A2908.egf_coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_pow, Finset.sum_mul, Finset.sum_mul, Audit.A2908.egf_coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hpow : (PowerSeries.exp ℂ) ^ l *
      (PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) ^ (j - l) =
      PowerSeries.rescale ((2 * (l : ℤ) - (j : ℤ)) : ℂ) (PowerSeries.exp ℂ) := by
    rw [PowerSeries.exp_pow_eq_rescale_exp, Audit.A2908.rescale_exp_pow,
      PowerSeries.exp_mul_exp_eq_exp_add]
    congr 1
    have hsub' : ((j - l : ℕ) : ℂ) = (j : ℂ) - (l : ℂ) := Nat.cast_sub hlj
    rw [hsub']
    push_cast
    ring
  have hterm : (PowerSeries.exp ℂ) ^ l *
      (PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) ^ (j - l) *
      (Nat.choose j l : PowerSeries ℂ) * (-2 : PowerSeries ℂ) ^ (k - j) *
      (Nat.choose k j : PowerSeries ℂ) =
      PowerSeries.C ((Nat.choose k j : ℂ) * (-2 : ℂ) ^ (k - j) * (Nat.choose j l : ℂ)) *
        PowerSeries.rescale ((2 * (l : ℤ) - (j : ℤ)) : ℂ) (PowerSeries.exp ℂ) := by
    rw [hpow]
    have h2 : (-2 : PowerSeries ℂ) ^ (k - j) = PowerSeries.C ((-2 : ℂ) ^ (k - j)) := by
      rw [map_pow, map_neg, map_ofNat]
    rw [h2, map_mul, map_mul, map_natCast, map_natCast]
    ring
  rw [hterm, Audit.A2908.egf_coeff_C_mul, Audit.A2908.egf_coeff_exp]
  push_cast
  ring

theorem solution : Audit.A2908.claim_21 ↔ Audit.A2908s21.claim_1 := by
  unfold Audit.A2908.claim_21 Audit.A2908s21.claim_1
  refine forall₂_congr fun n k => ?_
  rw [T_nk_eq_cast]
  have hrhs : (2 : ℂ) ^ (-(n : ℤ)) * ((2 * k).factorial : ℂ) *
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℂ) * Audit.A2908.y2 j k 1 * Audit.A2908.T_nk (n - j) k =
      ((((2 : ℚ) ^ n)⁻¹ * (((2 * k).factorial : ℕ) : ℚ) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℚ) * Audit.A2908s21.y2seq j k * Audit.A2908s21.Tcent (n - j) k : ℚ) : ℂ) := by
    simp_rw [y2_one_eq_cast, T_nk_eq_cast]
    push_cast
    rw [zpow_neg, zpow_natCast]
  rw [hrhs, Rat.cast_inj]

end Sub.S2908s21
