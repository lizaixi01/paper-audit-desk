import Mathlib
import Audit.A3064
import Audit.A3064s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s11

open PowerSeries

private noncomputable def centralTaylorForm (n k : ℕ) (a : ℂ) : ℂ :=
  coeff n
    (PowerSeries.C (1 / ((2 * k).factorial : ℂ)) *
      (PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ) + 2) ^ k) * (n.factorial : ℂ)

private theorem central_agrees (n k : ℕ) (a : ℂ) : Audit.A3064.y2 n k a = centralTaylorForm n k a := by
  unfold Audit.A3064.y2 Audit.A3064.F_y2 Audit.A3064.egf_coeff centralTaylorForm
  rw [PowerSeries.smul_eq_C_mul, one_div, mul_comm (n.factorial : ℂ)]


private noncomputable def firstTaylorForm (n k : ℕ) (a : ℂ) : ℂ :=
  coeff n (PowerSeries.C (1 / (k.factorial : ℂ)) * (PowerSeries.C a * exp ℂ + 1) ^ k) * (n.factorial : ℂ)

private theorem first_agrees (n k : ℕ) (a : ℂ) : Audit.A3064.y1 n k a = firstTaylorForm n k a := by
  unfold Audit.A3064.y1 Audit.A3064.F_y1 Audit.A3064.egf_coeff firstTaylorForm
  rw [PowerSeries.smul_eq_C_mul, one_div, mul_comm (n.factorial : ℂ)]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_11 ↔ Audit.A3064s11.claim_1 := by
  have hcentral : Audit.A3064.y2 = centralTaylorForm := funext (fun n => funext (fun k => funext (central_agrees n k)))
  unfold Audit.A3064.claim_11 Audit.A3064s11.claim_1
  refine forall_congr' (fun n => forall_congr' (fun k => forall_congr' (fun a => imp_congr_right (fun _ => ?_))))
  change _ ↔ firstTaylorForm n (2 * k) a = a ^ k * ∑ j ∈ Finset.range (n + 1),
    (Nat.choose n j : ℂ) * (k : ℂ) ^ (n - j) * centralTaylorForm j k a
  rw [first_agrees, hcentral]

end Sub.S3064s11
