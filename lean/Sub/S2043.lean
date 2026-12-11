import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2043

open Audit.A1633

theorem sum_affine_int {K : Type} [Field K] [Fintype K]
    (f : K → ℤ) (a b : K) (ha : a ≠ 0) :
    ∑ x : K, f (a * x + b) = ∑ x : K, f x := by
  classical
  exact Equiv.sum_comp ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)) f

theorem sum_char_sq_sub {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (h2 : (2 : K) ≠ 0) (d : K) :
    ∑ x : K, quadraticChar K (x ^ 2 - d) =
      if d = 0 then (Fintype.card K : ℤ) - 1 else -1 := by
  classical
  have hc (x : K) :
      quadraticChar K (x ^ 2 - d) + 1 =
        ∑ y : K, if y ^ 2 = x ^ 2 - d then (1 : ℤ) else 0 := by
    simpa only [Set.toFinset_ofPred, Finset.sum_boole]
      using (quadraticChar_card_sqrts hK (x ^ 2 - d)).symm
  have ht (x : K) :
      (∑ y : K, if y ^ 2 = x ^ 2 - d then (1 : ℤ) else 0) =
        ∑ z : K, if z * (2 * x - z) = d then (1 : ℤ) else 0 := by
    apply Fintype.sum_equiv (Equiv.subLeft x)
    intro y
    change (if y ^ 2 = x ^ 2 - d then (1 : ℤ) else 0) =
      if (x - y) * (2 * x - (x - y)) = d then 1 else 0
    congr 1
    apply propext
    constructor <;> intro h <;> linear_combination -h
  have hz (z : K) :
      (∑ x : K, if z * (2 * x - z) = d then (1 : ℤ) else 0) =
        if z = 0 then (if d = 0 then (Fintype.card K : ℤ) else 0) else 1 := by
    by_cases h : z = 0
    · subst z
      by_cases hd : d = 0 <;> simp [hd, eq_comm]
    · rw [ite_eq_right h]
      calc
        _ = ∑ x : K, if (z * 2) * x + -(z ^ 2) = d then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [show z * (2 * x - z) = (z * 2) * x + -(z ^ 2) by ring]
        _ = ∑ w : K, if w = d then (1 : ℤ) else 0 :=
          sum_affine_int (fun w : K => if w = d then (1 : ℤ) else 0)
            (z * 2) (-(z ^ 2)) (mul_ne_zero h h2)
        _ = 1 := by simp
  have H : (∑ x : K, quadraticChar K (x ^ 2 - d)) + Fintype.card K =
      (if d = 0 then (Fintype.card K : ℤ) else 0) +
        ((Fintype.card K : ℤ) - 1) := by
    calc
      _ = ∑ x : K, (quadraticChar K (x ^ 2 - d) + 1) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ x : K, ∑ z : K, if z * (2 * x - z) = d then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hc, ht]
      _ = ∑ z : K, ∑ x : K, if z * (2 * x - z) = d then (1 : ℤ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        simp_rw [hz]
        have hi (z : K) :
            (if z = 0 then (if d = 0 then (Fintype.card K : ℤ) else 0) else 1) =
              (if z = 0 then (if d = 0 then (Fintype.card K : ℤ) else 0) - 1 else 0) + 1 := by
          split_ifs <;> ring
        simp_rw [hi, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring
  by_cases hd : d = 0 <;> simp [hd] at H ⊢ <;> omega

theorem char_cross {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) :
    ∑ x : K, quadraticChar K x * quadraticChar K (x + 1) = -1 := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have he (x : K) : quadraticChar K x * quadraticChar K (x + 1) =
      quadraticChar K ((2 * x + 1) ^ 2 - 1) := by
    rw [show (2 * x + 1) ^ 2 - 1 = 2 ^ 2 * (x * (x + 1)) by ring,
      map_mul, quadraticChar_sq_one' h2, one_mul, map_mul]
  simp_rw [he]
  rw [sum_affine_int (fun x : K => quadraticChar K (x ^ 2 - 1)) 2 1 h2,
    sum_char_sq_sub hK h2]
  simp

theorem char_pair_count {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (s t : ℤ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    4 * ((Finset.univ.filter (fun x : K =>
      quadraticChar K x = s ∧ quadraticChar K (x + 1) = t)).card : ℤ) =
      Fintype.card K - 2 - s * quadraticChar K (-1) - t - s * t := by
  classical
  have hp (x : K) :
      4 * (if quadraticChar K x = s ∧ quadraticChar K (x + 1) = t then (1 : ℤ) else 0) =
        1 + s * quadraticChar K x + t * quadraticChar K (x + 1) +
          s * t * (quadraticChar K x * quadraticChar K (x + 1)) -
          (if x = 0 then 1 + t else 0) -
          (if x = -1 then 1 + s * quadraticChar K (-1) else 0) := by
    by_cases hx : x = 0
    · subst x
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
    by_cases hx1 : x = -1
    · subst x
      rcases quadraticChar_dichotomy (F := K) (neg_ne_zero.mpr one_ne_zero) with hm | hm <;>
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [hm]
    have hxp : x + 1 ≠ 0 := by simpa [eq_neg_iff_add_eq_zero] using hx1
    rcases quadraticChar_dichotomy hx with hc | hc <;>
      rcases quadraticChar_dichotomy hxp with hd | hd <;>
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      norm_num [hc, hd, hx, hx1]
  have H := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun x _ => hp x)
  have hshift : (∑ x : K, quadraticChar K (x + 1)) = 0 := by
    simpa only [one_mul] using
      (sum_affine_int (fun x : K => quadraticChar K x) 1 1 one_ne_zero).trans
        (quadraticChar_sum_zero hK)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  rw [quadraticChar_sum_zero hK, hshift, char_cross hK] at H
  linarith

theorem cyclotomic_count_sum {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (i j : Fin 2) :
    cyclotomicNumber K i j =
      (Finset.univ.filter (fun x : K =>
        quadraticChar K x = (if i = 0 then 1 else -1) ∧
        quadraticChar K (x + 1) = (if j = 0 then 1 else -1))).card := by
  classical
  have hq (x : K) : quadChar x = quadraticChar K x := by
    simp only [quadChar, quadraticChar_apply, quadraticCharFun]
    split_ifs <;> rfl
  symm
  apply Finset.card_bij (fun x _ => (x, x + 1))
  · intro x hx
    fin_cases i <;> fin_cases j <;>
      simpa [cyclotomicClass, hq, Finset.mem_filter, Finset.mem_product] using hx
  · intro x hx y hy he
    exact congrArg Prod.fst he
  · intro y hy
    have hy' := hy
    simp only [Finset.mem_filter, Finset.mem_product] at hy'
    refine ⟨y.1, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simpa [cyclotomicClass, hq, Finset.mem_filter, ← hy'.2] using hy'.1
    · exact Prod.ext rfl hy'.2

theorem solution : Audit.A1633.claim_6 := by
  classical
  intro K _ _ p n hp hodd hn hcard
  have hK : ringChar K ≠ 2 := by
    intro h
    have he := FiniteField.even_card_of_char_two h
    have ho : Odd (p ^ n) := hodd.pow
    rw [hcard] at he
    exact (Nat.not_even_iff_odd.mpr ho) (Nat.even_iff.mpr he)
  have hc (i j : Fin 2) :
      4 * (cyclotomicNumber K i j : ℤ) =
        (p ^ n : ℤ) - 2 - (if i = 0 then 1 else -1) * quadraticChar K (-1) -
        (if j = 0 then 1 else -1) -
        (if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) := by
    rw [cyclotomic_count_sum]
    simpa only [hcard, Nat.cast_pow] using
      char_pair_count hK (if i = 0 then 1 else -1) (if j = 0 then 1 else -1)
        (by split_ifs <;> simp) (by split_ifs <;> simp)
  have h00 := congrArg (fun z : ℤ => (z : ℚ)) (hc 0 0)
  have h01 := congrArg (fun z : ℤ => (z : ℚ)) (hc 0 1)
  have h10 := congrArg (fun z : ℤ => (z : ℚ)) (hc 1 0)
  have h11 := congrArg (fun z : ℤ => (z : ℚ)) (hc 1 1)
  push_cast at h00 h01 h10 h11
  constructor
  · intro hmod
    have hm : quadraticChar K (-1) = 1 := by
      apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      rw [FiniteField.isSquare_neg_one_iff, hcard, hmod]
      decide
    norm_num [hm] at h00 h01 h10 h11
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro hmod
    have hm : quadraticChar K (-1) = -1 := by
      apply quadraticChar_neg_one_iff_not_isSquare.mpr
      rw [FiniteField.isSquare_neg_one_iff, hcard, hmod]
      simp
    norm_num [hm] at h00 h01 h10 h11
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Sub.S2043
