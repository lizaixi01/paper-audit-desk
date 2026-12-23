import Mathlib
import Audit.A8553

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9306

open Audit.A8553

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

theorem w54_const_wbase (lam : ℂ) :
    PowerSeries.constantCoeff (smkWbase lam) = lam + lam⁻¹ + 2 := by
  unfold smkWbase
  simp [map_add, PowerSeries.constantCoeff_C, w54_const_exp, map_mul, map_ofNat]

-- Theorem 11 (frozen in A7296): false as formalised, since in smkEneg the
-- power k applies to the coefficient, not to the series.

theorem w54_egf_exp_pow (c : ℂ) (j : ℕ) : ∀ n : ℕ,
    (n.factorial : ℂ) * PowerSeries.coeff n ((smkExp c) ^ j) = ((j : ℂ) * c) ^ n := by
  induction j with
  | zero =>
      intro n
      simp [PowerSeries.coeff_one]
      cases n <;> simp
  | succ j ih =>
      intro n
      rw [pow_succ, w54_egf_mul]
      have hsum : ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
            ((m.factorial : ℂ) * PowerSeries.coeff m ((smkExp c) ^ j)) *
            (((n - m).factorial : ℂ) * PowerSeries.coeff (n - m) (smkExp c)) =
          ∑ m ∈ Finset.range (n + 1), ((j : ℂ) * c) ^ m * c ^ (n - m) * (n.choose m : ℂ) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [ih m, w54_egf_exp]
        ring
      rw [hsum, ← add_pow]
      push_cast
      ring_nf

theorem w54_egf_base_pow (lam c : ℂ) (k n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n ((PowerSeries.C lam * smkExp c + 1) ^ k) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * lam ^ j * ((j : ℂ) * c) ^ n := by
  rw [add_pow, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hterm : (PowerSeries.C lam * smkExp c) ^ j * (1 : PowerSeries ℂ) ^ (k - j) *
        ((k.choose j : ℕ) : PowerSeries ℂ) =
      PowerSeries.C ((k.choose j : ℂ) * lam ^ j) * (smkExp c) ^ j := by
    rw [mul_pow, ← map_pow]
    simp only [one_pow, mul_one]
    rw [show ((k.choose j : ℕ) : PowerSeries ℂ) = PowerSeries.C (k.choose j : ℂ) by simp,
      map_mul]
    ring
  rw [hterm, w54_egf_C_mul, w54_egf_exp_pow]

theorem w54_y1_explicit (n k : ℕ) (lam : ℂ) :
    smkY1 n k lam = (k.factorial : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * lam ^ j * (j : ℂ) ^ n := by
  unfold smkY1
  rw [w54_egf_C_mul, w54_egf_base_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem w54_y3_explicit (n k : ℕ) (lam : ℂ) (x : ℝ) :
    smkY3 n k lam 1 x = (k.factorial : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * lam ^ j *
        (((k : ℝ) * x + (j : ℝ) * (1 - x) : ℝ) : ℂ) ^ n := by
  unfold smkY3
  rw [w54_egf_C_mul, w54_egf_mul]
  congr 1
  calc ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
          ((m.factorial : ℂ) * PowerSeries.coeff m (smkExp ((x * (k : ℝ) : ℝ) : ℂ))) *
          (((n - m).factorial : ℂ) * PowerSeries.coeff (n - m)
            ((PowerSeries.C lam * smkExp (((1 - x : ℝ)) : ℂ) + 1) ^ k))
      = ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * lam ^ j * ((n.choose m : ℂ) *
            ((x * (k : ℝ) : ℝ) : ℂ) ^ m * ((j : ℂ) * ((1 - x : ℝ) : ℂ)) ^ (n - m)) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [w54_egf_exp, w54_egf_base_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n + 1),
          (k.choose j : ℂ) * lam ^ j * ((n.choose m : ℂ) *
            ((x * (k : ℝ) : ℝ) : ℂ) ^ m * ((j : ℂ) * ((1 - x : ℝ) : ℂ)) ^ (n - m)) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * lam ^ j *
          (((k : ℝ) * x + (j : ℝ) * (1 - x) : ℝ) : ℂ) ^ n := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum]
        congr 1
        have hcast : (((k : ℝ) * x + (j : ℝ) * (1 - x) : ℝ) : ℂ) =
            ((x * (k : ℝ) : ℝ) : ℂ) + (j : ℂ) * ((1 - x : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hcast, add_pow]
        apply Finset.sum_congr rfl
        intro m _
        ring

theorem w54_nat_add_one_ne_zero (n : ℕ) : ((n : ℂ) + 1) ≠ 0 := by
  have h : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h]
  exact_mod_cast Nat.succ_ne_zero n

theorem w54_integral_term (n k j : ℕ) :
    ∫ x in (0 : ℝ)..(1 : ℝ), (((k : ℝ) * x + (j : ℝ) * (1 - x) : ℝ) : ℂ) ^ n =
      (∑ m ∈ Finset.range (n + 1), (k : ℂ) ^ m * (j : ℂ) ^ (n - m)) / ((n : ℂ) + 1) := by
  have hgeom : (∑ m ∈ Finset.range (n + 1), (k : ℂ) ^ m * (j : ℂ) ^ (n - m)) *
        ((k : ℂ) - (j : ℂ)) = (k : ℂ) ^ (n + 1) - (j : ℂ) ^ (n + 1) := by
    have h := geom_sum₂_mul (k : ℂ) (j : ℂ) (n + 1)
    simpa using h
  by_cases hkj : k = j
  · subst hkj
    have hint : ∫ x in (0 : ℝ)..(1 : ℝ), (((k : ℝ) * x + (k : ℝ) * (1 - x) : ℝ) : ℂ) ^ n =
        (k : ℂ) ^ n := by
      have hfun : ∀ x : ℝ, (((k : ℝ) * x + (k : ℝ) * (1 - x) : ℝ) : ℂ) ^ n = (k : ℂ) ^ n := by
        intro x
        congr 1
        push_cast
        ring
      simp_rw [hfun]
      simp
    rw [hint]
    rw [eq_div_iff (w54_nat_add_one_ne_zero n)]
    rw [Finset.sum_congr rfl (g := fun _m : ℕ => (k : ℂ) ^ n) (by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← pow_add, Nat.add_sub_cancel' hmn])]
    simp [Finset.sum_const, Finset.card_range]
    ring
  · have hd : (k : ℝ) - (j : ℝ) ≠ 0 := by
      intro hcon
      apply hkj
      have : (k : ℝ) = (j : ℝ) := by linarith
      exact_mod_cast this
    have hfun : ∀ x : ℝ, (((k : ℝ) * x + (j : ℝ) * (1 - x) : ℝ) : ℂ) ^ n =
        (((j : ℝ) + ((k : ℝ) - (j : ℝ)) * x : ℝ) : ℂ) ^ n := by
      intro x
      congr 1
      push_cast
      ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_comp_add_mul (fun u : ℝ => ((u : ℂ)) ^ n) hd (j : ℝ)]
    have hupper : (j : ℝ) + ((k : ℝ) - (j : ℝ)) * 1 = (k : ℝ) := by ring
    have hlower : (j : ℝ) + ((k : ℝ) - (j : ℝ)) * 0 = (j : ℝ) := by ring
    rw [hupper, hlower]
    have hpowint : ∫ u in (j : ℝ)..(k : ℝ), ((u : ℂ)) ^ n =
        (((k : ℝ) ^ (n + 1) - (j : ℝ) ^ (n + 1)) / ((n : ℝ) + 1) : ℝ) := by
      have h1 : ∀ u : ℝ, ((u : ℂ)) ^ n = ((u ^ n : ℝ) : ℂ) := by
        intro u
        push_cast
        ring
      simp_rw [h1]
      rw [intervalIntegral.integral_ofReal, integral_pow]
    rw [hpowint]
    have hdC : (k : ℂ) - (j : ℂ) ≠ 0 := by
      intro hcon
      apply hd
      have h2 : (k : ℂ) = (j : ℂ) := by linear_combination hcon
      have h3 : (k : ℝ) = (j : ℝ) := by exact_mod_cast h2
      linarith
    have hform : ((k : ℝ) - (j : ℝ))⁻¹ •
          ((((k : ℝ) ^ (n + 1) - (j : ℝ) ^ (n + 1)) / ((n : ℝ) + 1) : ℝ) : ℂ) =
        ((k : ℂ) ^ (n + 1) - (j : ℂ) ^ (n + 1)) /
          (((n : ℂ) + 1) * ((k : ℂ) - (j : ℂ))) := by
      simp only [Complex.real_smul]
      push_cast
      field_simp
    rw [hform, eq_div_iff (w54_nat_add_one_ne_zero n)]
    field_simp [w54_nat_add_one_ne_zero n, hdC]
    linear_combination -hgeom

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  have h02 := h 0 2 (by norm_num) (by norm_num) (by norm_num)
  have hW : smkW 0 2 = 2 / 9 := by
    unfold smkW
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      w54_const_wbase]
    norm_num
  have hEs : smkEs 0 1 1 2 = 4 / 5 := by
    unfold smkEs
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
      PowerSeries.constantCoeff_inv, map_add, PowerSeries.constantCoeff_C,
      w54_const_exp]
    norm_num
  rw [hW] at h02
  simp [hEs] at h02
  norm_num at h02

-- Theorem 17, repaired with lam ≠ -1 (claim_18): false as printed.

theorem prove_claim_16 : claim_16 := by
  intro n hn k lam hlam hlam1
  have hconst : PowerSeries.constantCoeff (smkWbase lam) ≠ 0 := by
    rw [w54_const_wbase]
    have h : lam + lam⁻¹ + 2 = (lam + 1) ^ 2 / lam := by
      field_simp
      ring
    rw [h]
    apply div_ne_zero _ hlam
    apply pow_ne_zero
    intro hcon
    apply hlam1
    have : lam = -1 := by linear_combination hcon
    exact this
  have hprod : (PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) * (smkWbase lam) ^ k) *
      ((smkWbase lam)⁻¹) ^ k = PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) := by
    have h1 : (smkWbase lam) ^ k * ((smkWbase lam)⁻¹) ^ k = 1 := by
      rw [← mul_pow, PowerSeries.mul_inv_cancel _ hconst, one_pow]
    calc (PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) * (smkWbase lam) ^ k) *
          ((smkWbase lam)⁻¹) ^ k
        = PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) *
            ((smkWbase lam) ^ k * ((smkWbase lam)⁻¹) ^ k) := by ring
      _ = PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) := by rw [h1, mul_one]
  have hsum : ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) * smkWk (n - m) k lam *
        smkY2 m k lam =
      (n.factorial : ℂ) * PowerSeries.coeff n
        ((PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) * (smkWbase lam) ^ k) *
          ((smkWbase lam)⁻¹) ^ k) := by
    rw [w54_egf_mul]
    apply Finset.sum_congr rfl
    intro m _
    unfold smkWk smkY2 smkWbase
    ring
  rw [hsum, hprod, PowerSeries.coeff_C]
  simp [Nat.pos_iff_ne_zero.mp hn]

-- Theorem 14, repaired with lam ≠ -1 and lam ^ 2 + 1 ≠ 0 (claim_15): false as printed.

theorem prove_claim_17 : claim_17 := by
  intro n k x lam _ _
  unfold smkWkx smkWk
  rw [w54_egf_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [w54_egf_exp]
  ring

-- Theorem 15, repaired with lam ≠ -1 (claim_16).

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  have h1 := h 1 0 1 2 (by norm_num) (by norm_num)
  have hL : smkWkx 1 0 1 2 = 1 := by
    unfold smkWkx
    simp only [pow_zero, one_mul, Complex.ofReal_one]
    simpa using w54_egf_exp (1 : ℂ) 1
  have hE : ∀ (m : ℕ) (y : ℝ) (lam : ℂ), smkE1 m 0 y lam = (y : ℂ) ^ m := by
    intro m y lam
    unfold smkE1
    simp [w54_egf_exp]
  rw [hL] at h1
  simp [Finset.sum_range_succ, hE] at h1

end Sub.S9306
