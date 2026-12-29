import Mathlib
import Audit.A3064
import Audit.A3064s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s24

open Audit.A3064

private theorem moment (n k : ℕ) (z : ℂ) :
    iteratedDeriv n (fun t : ℂ => (z * Complex.exp t + 1) ^ k) 0 =
      egf_coeff n ((PowerSeries.C z * PowerSeries.exp ℂ + 1) ^ k) := by
  let g := fun j : ℕ => fun t : ℂ =>
    ((k.choose j : ℂ) * z ^ j) * Complex.exp ((j : ℂ) * t)
  have eq : (fun t : ℂ => (z * Complex.exp t + 1) ^ k) =
      (fun t : ℂ => ∑ j ∈ Finset.range (k+1), g j t) := by
    funext t
    rw [add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [g]
    rw [Complex.exp_nat_mul,mul_pow,one_pow]
    ring
  have smooth : ∀ j ∈ Finset.range (k+1), ContDiffAt ℂ n (g j) 0 := by
    intro j _
    dsimp [g]
    fun_prop
  rw [eq,iteratedDeriv_fun_sum smooth,add_pow,egf_coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [g]
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp only [mul_zero,Complex.exp_zero,one_pow,mul_one]
  rw [mul_pow,
      ←map_pow,PowerSeries.exp_pow_eq_rescale_exp]
  have hs : PowerSeries.C (z ^ j) *
        PowerSeries.rescale (j : ℂ) (PowerSeries.exp ℂ) *
        (↑(k.choose j) : PowerSeries ℂ) =
      PowerSeries.C ((k.choose j : ℂ) * z ^ j) *
        PowerSeries.rescale (j : ℂ) (PowerSeries.exp ℂ) := by
    rw [map_mul,map_natCast]
    ring
  rw [hs,egf_coeff_C_mul,egf_coeff_exp]

private theorem normalized_y (n k : ℕ) (z : ℂ) :
    Audit.A3064s24.y1 n k z = y1 n k z / n.factorial := by
  unfold Audit.A3064s24.y1 y1 F_y1
  simp_rw [div_eq_mul_inv]
  rw [iteratedDeriv_mul_const_field,moment,egf_coeff_smul]
  ring

private theorem normalized_E (n k : ℕ) (z : ℂ) :
    Audit.A3064s24.ApostolEulerNeg n k z = E_neg n k z / n.factorial := by
  unfold Audit.A3064s24.ApostolEulerNeg E_neg G_E_neg
  simp_rw [div_pow,div_eq_mul_inv]
  rw [iteratedDeriv_mul_const_field,moment,mul_pow,←map_pow,
    egf_coeff_C_mul,inv_pow]
  ring

theorem solution : Audit.A3064.claim_24 ↔ Audit.A3064s24.claim_1 := by
  have h (n k : ℕ) (z : ℂ) :
      (E_neg n k z = (k.factorial : ℂ) * (2 : ℂ) ^ (-(k : ℤ)) * y1 n k z) ↔
      (Audit.A3064s24.ApostolEulerNeg n k z =
        k.factorial * (2 : ℂ)⁻¹ ^ k * Audit.A3064s24.y1 n k z) := by
    rw [normalized_E,normalized_y,←mul_div_assoc,zpow_neg,zpow_natCast,inv_pow]
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    exact (div_left_inj' hn).symm
  exact ⟨fun a n k z => (h n k z).mp (a n k z), fun b n k z => (h n k z).mpr (b n k z)⟩

end Sub.S3064s24
