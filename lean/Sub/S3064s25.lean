import Mathlib
import Audit.A3064
import Audit.A3064s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s25

open PowerSeries

private noncomputable def centralTaylorForm (n k : ℕ) (a : ℂ) : ℂ :=
  coeff n
    (PowerSeries.C (1 / ((2 * k).factorial : ℂ)) *
      (PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ) + 2) ^ k) * (n.factorial : ℂ)

private theorem central_agrees (n k : ℕ) (a : ℂ) : Audit.A3064.y2 n k a = centralTaylorForm n k a := by
  unfold Audit.A3064.y2 Audit.A3064.F_y2 Audit.A3064.egf_coeff centralTaylorForm
  rw [PowerSeries.smul_eq_C_mul, one_div, mul_comm (n.factorial : ℂ)]


private noncomputable def secondKindTaylorForm (n j : ℕ) (a : ℂ) : ℂ :=
  coeff n (((PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ)) *
    PowerSeries.C (1 / 2 : ℂ)) ^ j) * (n.factorial : ℂ)

private theorem second_kind_agrees (n j : ℕ) (a : ℂ) :
    Audit.A3064.E_star_neg n j a = secondKindTaylorForm n j a := by
  unfold Audit.A3064.E_star_neg Audit.A3064.egf_coeff Audit.A3064.F_N_neg secondKindTaylorForm
  rw [one_div, mul_comm (PowerSeries.C ((2 : ℂ)⁻¹)), mul_comm (n.factorial : ℂ)]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_25 ↔ Audit.A3064s25.claim_1 := by
  have h : Audit.A3064.E_star_neg = secondKindTaylorForm :=
    funext (fun n => funext (fun j => funext (second_kind_agrees n j)))
  unfold Audit.A3064.claim_25 Audit.A3064s25.claim_1
  refine forall_congr' (fun n => forall_congr' (fun k => forall_congr' (fun a => imp_congr_right (fun _ => ?_))))
  change _ ↔ centralTaylorForm n k a = ((2 : ℂ) ^ k / ((2 * k).factorial : ℂ)) *
    ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * secondKindTaylorForm n j a
  rw [central_agrees, h]

end Sub.S3064s25
