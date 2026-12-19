import Mathlib
import Audit.A2908
import Audit.A2908s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2908s27

open PowerSeries

private noncomputable def centralTaylorForm (n k : ℕ) (a : ℂ) : ℂ :=
  coeff n
    (PowerSeries.C (1 / ((2 * k).factorial : ℂ)) *
      (PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ) + 2) ^ k) * (n.factorial : ℂ)

private noncomputable def negativeEuler (n j : ℕ) (x a : ℂ) : ℂ :=
  coeff n (((PowerSeries.C a * exp ℂ + 1) * PowerSeries.C (1 / 2 : ℂ)) ^ j * rescale x (exp ℂ)) *
    (n.factorial : ℂ)

private theorem central_agrees (n k : ℕ) (a : ℂ) : Audit.A2908.y2 n k a = centralTaylorForm n k a := by
  unfold Audit.A2908.y2 Audit.A2908.F_y2 Audit.A2908.egf_coeff centralTaylorForm
  rw [PowerSeries.smul_eq_C_mul, one_div, mul_comm (n.factorial : ℂ)]

private theorem euler_agrees (n j : ℕ) (x a : ℂ) :
    Audit.A2908.E_neg_poly n j x a = negativeEuler n j x a := by
  unfold Audit.A2908.E_neg_poly Audit.A2908.egf_coeff Audit.A2908.F_P1_neg Audit.A2908.G_E_neg negativeEuler
  rw [one_div, mul_comm (PowerSeries.C ((2 : ℂ)⁻¹)), mul_comm (n.factorial : ℂ)]

private theorem sums_agree (n k : ℕ) (a : ℂ) :
    (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * a ^ (-(j : ℤ)) *
      Audit.A2908.E_neg_poly n j (-(j : ℂ) / 2) (a ^ 2)) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (a⁻¹) ^ j *
        negativeEuler n j (-(j : ℂ) / 2) (a ^ 2) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zpow_neg, zpow_natCast, inv_pow, euler_agrees]

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A2908.claim_27 ↔ Audit.A2908s27.claim_1 := by
  unfold Audit.A2908.claim_27 Audit.A2908s27.claim_1
  refine forall_congr' (fun n => forall_congr' (fun k => forall_congr' (fun a => imp_congr_right (fun _ => ?_))))
  change _ ↔ centralTaylorForm n k a = ((-1 : ℂ) ^ n * (2 : ℂ) ^ (n + k) / ((2 * k).factorial : ℂ)) *
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (a⁻¹) ^ j *
        negativeEuler n j (-(j : ℂ) / 2) (a ^ 2))
  rw [central_agrees, sums_agree]

end Sub.S2908s27
