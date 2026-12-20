import Mathlib
import Audit.A7296

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8556

open Audit.A7296

theorem w54_egf_mul (φ ψ : PowerSeries ℂ) (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (φ * ψ) =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
        ((m.factorial : ℂ) * PowerSeries.coeff m φ) *
        (((n - m).factorial : ℂ) * PowerSeries.coeff (n - m) ψ) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i φ * PowerSeries.coeff j ψ) n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hchoose : (n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  calc (n.factorial : ℂ) * (PowerSeries.coeff m φ * PowerSeries.coeff (n - m) ψ)
      = ((n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ)) *
          (PowerSeries.coeff m φ * PowerSeries.coeff (n - m) ψ) := by rw [hchoose]
    _ = (n.choose m : ℂ) * ((m.factorial : ℂ) * PowerSeries.coeff m φ) *
          (((n - m).factorial : ℂ) * PowerSeries.coeff (n - m) ψ) := by ring

theorem w54_egf_exp (c : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (smkExp c) = c ^ n := by
  unfold smkExp
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp
  field_simp

theorem w54_egf_C_mul (a : ℂ) (φ : PowerSeries ℂ) (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (PowerSeries.C a * φ) =
      a * ((n.factorial : ℂ) * PowerSeries.coeff n φ) := by
  rw [PowerSeries.coeff_C_mul]
  ring

theorem w54_const_exp (c : ℂ) : PowerSeries.constantCoeff (smkExp c) = 1 := by
  unfold smkExp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem refute_claim_11 : ¬ Audit.A7296.claim_11 := by
  intro h
  have h12 := h 1 2 1
  have hexp : PowerSeries.coeff 1 (smkExp (1 : ℂ)) = 1 := by
    simpa using w54_egf_exp (1 : ℂ) 1
  have hcoeff1 : PowerSeries.coeff 1 (PowerSeries.C (1 : ℂ) * smkExp 1 + 1) = 1 := by
    simp [map_add, hexp, PowerSeries.coeff_one]
  have hcoeff0 : PowerSeries.coeff 0 (PowerSeries.C (1 : ℂ) * smkExp 1 + 1) = 2 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, w54_const_exp, map_one,
      mul_one]
    norm_num
  have hL : smkEneg 1 2 1 = 1 / 4 := by
    unfold smkEneg
    rw [PowerSeries.C_inv, PowerSeries.coeff_C_mul, hcoeff1]
    norm_num
  have hR : smkY1 1 2 1 = 2 := by
    unfold smkY1
    rw [w54_egf_C_mul]
    have hsq : (1 : PowerSeries ℂ) = 1 := rfl
    have hpow : (PowerSeries.C (1 : ℂ) * smkExp 1 + 1) ^ 2 =
        (PowerSeries.C (1 : ℂ) * smkExp 1 + 1) * (PowerSeries.C (1 : ℂ) * smkExp 1 + 1) := by
      ring
    rw [hpow, w54_egf_mul]
    simp [Finset.sum_range_succ, hcoeff0, hcoeff1, w54_const_exp, hexp]
    norm_num
  rw [hL, hR] at h12
  norm_num at h12

-- Theorem 16, repaired with lam ≠ -1 (claim_17).

end Sub.S8556
