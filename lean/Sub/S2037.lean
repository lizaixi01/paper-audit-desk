import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2037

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

theorem solution : Audit.A1633.claim_4 := by
  classical
  intro K _ _ p n hp hodd hn hcard a2 a1 a0 ha2
  have hK : ringChar K ≠ 2 := by
    intro h
    have he := FiniteField.even_card_of_char_two h
    have ho : Odd (p ^ n) := hodd.pow
    rw [hcard] at he
    exact (Nat.not_even_iff_odd.mpr ho) (Nat.even_iff.mpr he)
  have h2 : (2 : K) ≠ 0 := by
    exact Ring.two_ne_zero hK
  have hq (x : K) : Audit.A1633.quadChar x = quadraticChar K x := by
    simp only [Audit.A1633.quadChar, quadraticChar_apply, quadraticCharFun]
    split_ifs <;> rfl
  simp_rw [hq]
  dsimp only [ne_eq]
  let d := a1 ^ 2 - 4 * a0 * a2
  have hf (x : K) :
      a2 * x ^ 2 + a1 * x + a0 =
        (a2 * (1 / (2 * a2)) ^ 2) * ((2 * a2 * x + a1) ^ 2 - d) := by
    dsimp [d]
    field_simp
    ring
  have hm : quadraticChar K (a2 * (1 / (2 * a2)) ^ 2) = quadraticChar K a2 := by
    rw [map_mul, quadraticChar_sq_one' (one_div_ne_zero (mul_ne_zero h2 ha2)), mul_one]
  have hs : (∑ x : K, quadraticChar K (a2 * x ^ 2 + a1 * x + a0)) =
      quadraticChar K a2 * (if d = 0 then (Fintype.card K : ℤ) - 1 else -1) := by
    have hv (x : K) : quadraticChar K (a2 * x ^ 2 + a1 * x + a0) =
        quadraticChar K a2 * quadraticChar K ((2 * a2 * x + a1) ^ 2 - d) := by
      rw [hf, map_mul, hm]
    simp_rw [hv]
    rw [← Finset.mul_sum, sum_affine_int
      (fun y : K => quadraticChar K (y ^ 2 - d)) (2 * a2) a1 (mul_ne_zero h2 ha2),
      sum_char_sq_sub hK h2]
  rw [hs]
  change quadraticChar K a2 * (if d = 0 then (Fintype.card K : ℤ) - 1 else -1) =
    if d ≠ 0 then -quadraticChar K a2 else ((p ^ n : ℤ) - 1) * quadraticChar K a2
  by_cases hd : d = 0 <;> simp [hd, hcard, mul_comm]

end Sub.S2037
