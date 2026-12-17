import Mathlib
import Audit.A3064
import Audit.A3064s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s9

open PowerSeries

private noncomputable def centralTaylorForm (n k : ℕ) (a : ℂ) : ℂ :=
  coeff n
    (PowerSeries.C (1 / ((2 * k).factorial : ℂ)) *
      (PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ) + 2) ^ k) * (n.factorial : ℂ)

private theorem central_agrees (n k : ℕ) (a : ℂ) : Audit.A3064.y2 n k a = centralTaylorForm n k a := by
  unfold Audit.A3064.y2 Audit.A3064.F_y2 Audit.A3064.egf_coeff centralTaylorForm
  rw [PowerSeries.smul_eq_C_mul, one_div, mul_comm (n.factorial : ℂ)]


private theorem sums_agree (n k : ℕ) (a : ℂ) :
    (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
      ∑ l ∈ Finset.range (j + 1), (Nat.choose j l : ℂ) *
        (((2 * (l : ℤ) - (j : ℤ)) : ℂ)) ^ n * a ^ (2 * (l : ℤ) - (j : ℤ))) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1), (Nat.choose j l : ℂ) *
          (2 * (l : ℂ) - (j : ℂ)) ^ n * a ^ (2 * (l : ℤ) - (j : ℤ)) := by
  refine Finset.sum_congr rfl (fun j _ => congrArg (fun z : ℂ => (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) * z) ?_)
  exact Finset.sum_congr rfl fun l _ => by rw [Int.cast_natCast l, Int.cast_natCast j]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_9 ↔ Audit.A3064s9.claim_1 := by
  unfold Audit.A3064.claim_9 Audit.A3064s9.claim_1
  refine forall_congr' (fun n => forall_congr' (fun k => forall_congr' (fun a => imp_congr_right (fun _ => ?_))))
  change _ ↔ centralTaylorForm n k a =
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1), (Nat.choose j l : ℂ) *
          (2 * (l : ℂ) - (j : ℂ)) ^ n * a ^ (2 * (l : ℤ) - (j : ℤ))) /
        ((2 * k).factorial : ℂ)
  rw [central_agrees, sums_agree, div_eq_mul_inv, mul_comm (((2 * k).factorial : ℂ)⁻¹)]

end Sub.S3064s9
