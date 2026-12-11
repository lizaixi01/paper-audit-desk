import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2191

theorem affine_sum {K : Type} [Field K] [Fintype K]
    (f : K → ℤ) (a b : K) (ha : a ≠ 0) :
    ∑ x : K, f (a * x + b) = ∑ x : K, f x := by
  classical
  exact Equiv.sum_comp ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)) f

-- 参考 S0033 的二次特征方法，以标准平方根计数 API 计算纤维。
theorem quadratic_fiber {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (a b : K) :
    (∑ x : K, if x ^ 2 + a * x + b = 0 then (1 : ℤ) else 0) =
      quadraticChar K (a ^ 2 - 4 * b) + 1 := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have he (x : K) : x ^ 2 + a * x + b = 0 ↔
      (2 * x + a) ^ 2 = a ^ 2 - 4 * b := by
    constructor
    · intro h
      linear_combination 4 * h
    · intro h
      have hh : (2 : K) ^ 2 * (x ^ 2 + a * x + b) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 h2)
  simp_rw [he]
  rw [affine_sum (fun y : K => if y ^ 2 = a ^ 2 - 4 * b then (1 : ℤ) else 0)
    2 a h2]
  simpa only [Set.toFinset_ofPred, Finset.sum_boole] using
    quadraticChar_card_sqrts hK (a ^ 2 - 4 * b)

-- 采用 M-GRAPH-02 的关联项重分组骨架，并显式处理零点边界。
theorem cubic_transform {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (a b : K) (hb : b ≠ 0) :
    (∑ x : K, quadraticChar K (x ^ 3 + a * x ^ 2 + b * x)) =
      ∑ x : K, quadraticChar K (x ^ 3 - 2 * a * x ^ 2 + (a ^ 2 - 4 * b) * x) := by
  classical
  have hf (x : K) : quadraticChar K (x ^ 3 + a * x ^ 2 + b * x) =
      if x = 0 then 0 else quadraticChar K (x + b / x + a) := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_right hx, show x ^ 3 + a * x ^ 2 + b * x =
          x ^ 2 * (x + b / x + a) by field_simp; ring,
        map_mul, quadraticChar_sq_one' hx, one_mul]
  have hg (x : K) :
      (∑ t : K, quadraticChar K (t + a) *
        (if x ^ 2 + -t * x + b = 0 then (1 : ℤ) else 0)) =
        if x = 0 then 0 else quadraticChar K (x + b / x + a) := by
    by_cases hx : x = 0
    · simp [hx, hb]
    · have he (t : K) : x ^ 2 + -t * x + b = 0 ↔ t = x + b / x := by
        constructor
        · intro h
          apply (mul_right_cancel₀ hx)
          field_simp
          linear_combination -h
        · intro h
          rw [h]
          field_simp
          ring
      simp_rw [he]
      simp [hx]
  have ht : (∑ x : K, quadraticChar K (x ^ 3 + a * x ^ 2 + b * x)) =
      ∑ t : K, quadraticChar K (t + a) *
        (quadraticChar K (t ^ 2 - 4 * b) + 1) := by
    simp_rw [hf, ← hg]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← Finset.mul_sum, quadratic_fiber hK]
    simp
  rw [ht]
  simp_rw [mul_add, mul_one, ← map_mul]
  have hs : (∑ x : K, quadraticChar K (x + a)) = ∑ x : K, quadraticChar K x := by
    simpa using affine_sum (quadraticChar K) 1 a one_ne_zero
  rw [Finset.sum_add_distrib, hs]
  rw [quadraticChar_sum_zero hK, add_zero]
  calc
    _ = ∑ x : K, quadraticChar K ((x + a) ^ 3 -
        2 * a * (x + a) ^ 2 + (a ^ 2 - 4 * b) * (x + a)) := by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      ring
    _ = _ := by
      simpa using affine_sum
        (fun x : K => quadraticChar K (x ^ 3 -
          2 * a * x ^ 2 + (a ^ 2 - 4 * b) * x)) 1 a one_ne_zero

theorem sum_square_sub {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (d : K) :
    ∑ x : K, quadraticChar K (x ^ 2 - d) =
      if d = 0 then (Fintype.card K : ℤ) - 1 else -1 := by
  classical
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have hc (x : K) : quadraticChar K (x ^ 2 - d) + 1 =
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
          affine_sum (fun w : K => if w = d then (1 : ℤ) else 0)
            (z * 2) (-(z ^ 2)) (mul_ne_zero h h2)
        _ = 1 := by simp
  have H : (∑ x : K, quadraticChar K (x ^ 2 - d)) + Fintype.card K =
      (if d = 0 then (Fintype.card K : ℤ) else 0) + ((Fintype.card K : ℤ) - 1) := by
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

theorem sum_monic_quadratic {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (a b : K) (hd : a ^ 2 - 4 * b ≠ 0) :
    ∑ x : K, quadraticChar K (x ^ 2 + a * x + b) = -1 := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have hf (x : K) : x ^ 2 + a * x + b =
      (1 / 2 : K) ^ 2 * ((2 * x + a) ^ 2 - (a ^ 2 - 4 * b)) := by
    field_simp
    ring
  simp_rw [hf, map_mul, quadraticChar_sq_one' (one_div_ne_zero h2), one_mul]
  rw [affine_sum (fun y : K => quadraticChar K (y ^ 2 - (a ^ 2 - 4 * b))) 2 a h2,
    sum_square_sub hK, ite_eq_right hd]

theorem quartic_sum {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (u : K) (hu : u ≠ 0)
    (hv : u + 1 ≠ 0) (hw : 1 - u ^ 2 ≠ 0) :
    (∑ z : K, quadraticChar K
      ((z ^ 2 - 4 * (u + 1) * z) * (z ^ 2 - 4 * z + 4 * u ^ 2))) =
      (∑ x : K, quadraticChar K ((u + 1) ^ 2 * x ^ 3 +
        (u ^ 2 - 2 * u - 2) * x ^ 2 + (1 - u ^ 2) * x)) - 1 := by
  classical
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  let a := u ^ 2 - 2 * u - 2
  let b := (u + 1) ^ 2 * (1 - u ^ 2)
  let P := fun x : K => x ^ 3 + a * x ^ 2 + b * x
  let Q := fun x : K => x ^ 3 - 2 * a * x ^ 2 + (a ^ 2 - 4 * b) * x
  let R := fun z : K => (z ^ 2 - 4 * (u + 1) * z) * (z ^ 2 - 4 * z + 4 * u ^ 2)
  have hn (x : K) : quadraticChar K (P ((u + 1) ^ 2 * x)) =
      quadraticChar K ((u + 1) ^ 2 * x ^ 3 +
        (u ^ 2 - 2 * u - 2) * x ^ 2 + (1 - u ^ 2) * x) := by
    have he : P ((u + 1) ^ 2 * x) = (u + 1) ^ 4 *
        ((u + 1) ^ 2 * x ^ 3 + a * x ^ 2 + (1 - u ^ 2) * x) := by
      dsimp [P, b]
      ring
    rw [he, show (u + 1) ^ 4 = ((u + 1) ^ 2) ^ 2 by ring,
      map_mul, quadraticChar_sq_one' (pow_ne_zero 2 hv), one_mul]
  have hp : (∑ x : K, quadraticChar K (P x)) =
      ∑ x : K, quadraticChar K ((u + 1) ^ 2 * x ^ 3 +
        (u ^ 2 - 2 * u - 2) * x ^ 2 + (1 - u ^ 2) * x) := by
    rw [← affine_sum (fun x : K => quadraticChar K (P x)) ((u + 1) ^ 2) 0
      (pow_ne_zero 2 hv)]
    simpa only [add_zero] using Finset.sum_congr rfl (fun x _ => hn x)
  have hpq : (∑ x : K, quadraticChar K (P x)) = ∑ x : K, quadraticChar K (Q x) :=
    cubic_transform hK a b (mul_ne_zero (pow_ne_zero 2 hv) hw)
  have he (x : K) : quadraticChar K (Q (-(4 * u ^ 2 * (u + 1)) * x + u ^ 2)) =
      quadraticChar K (R x⁻¹) + if x = 0 then 1 else 0 := by
    by_cases hx : x = 0
    · have hh : Q (u ^ 2) = (2 * u ^ 2 * (u + 1)) ^ 2 := by
        dsimp [Q, a, b]
        ring
      simp [hx, R, hh, quadraticChar_sq_one'
        (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hu)) hv)]
    · have hh : Q (-(4 * u ^ 2 * (u + 1)) * x + u ^ 2) =
          (2 * u ^ 2 * (u + 1) * x ^ 2) ^ 2 * R x⁻¹ := by
        dsimp [Q, R, a, b]
        field_simp
        ring
      rw [hh, map_mul, quadraticChar_sq_one'
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hu)) hv)
          (pow_ne_zero 2 hx)), one_mul, ite_eq_right hx, add_zero]
  have h4 : (4 : K) ≠ 0 := by simpa only [show (4 : K) = 2 ^ 2 by ring] using pow_ne_zero 2 h2
  have hq : (∑ x : K, quadraticChar K (Q x)) =
      (∑ z : K, quadraticChar K (R z)) + 1 := by
    rw [← affine_sum (fun x : K => quadraticChar K (Q x))
      (-(4 * u ^ 2 * (u + 1))) (u ^ 2)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hu)) hv))]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    have hi : (∑ x : K, quadraticChar K (R x⁻¹)) = ∑ z : K, quadraticChar K (R z) :=
      Equiv.sum_comp (Equiv.inv K) (fun z => quadraticChar K (R z))
    rw [hi]
    simp
  linarith

theorem character_identification {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (x : K) : Audit.A1633.quadChar x = quadraticChar K x := by
  simp only [Audit.A1633.quadChar, quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

theorem indicator_expansion (a b c : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (h : b = 0 → a = 1) :
    8 * (if a = -1 ∧ b = 1 ∧ c = 1 then (1 : ℤ) else 0) =
      (1 - a) * (1 + b) * (1 + c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num at *

theorem square_factor_sum {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (f : K → K) :
    (∑ z : K, quadraticChar K (z ^ 2 * f z)) =
      (∑ z : K, quadraticChar K (f z)) - quadraticChar K (f 0) := by
  classical
  have he (z : K) : quadraticChar K (z ^ 2 * f z) =
      quadraticChar K (f z) - if z = 0 then quadraticChar K (f 0) else 0 := by
    by_cases hz : z = 0
    · simp [hz]
    · rw [map_mul, quadraticChar_sq_one' hz, one_mul, ite_eq_right hz, sub_zero]
  simp_rw [he, Finset.sum_sub_distrib]
  simp

-- 按形式化卡单列非零条件，按类型转换修复卡统一在整数中计数。
theorem count_formula {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (hm : quadraticChar K (-1) = -1)
    (u : K) (hu : u ≠ 0) (hv : u + 1 ≠ 0) (hw : u - 1 ≠ 0)
    (he : quadraticChar K (u + 1) = quadraticChar K (u - 1)) :
    8 * (Audit.A1633.countT u : ℤ) =
      2 * (Fintype.card K : ℤ) - 14 + Audit.A1633.gamma1 u - Audit.A1633.gamma2 u +
        Audit.A1633.gamma1 (-u) - Audit.A1633.gamma2 (-u) := by
  classical
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have h4 : (4 : K) ≠ 0 := by simpa only [show (4 : K) = 2 ^ 2 by ring] using pow_ne_zero 2 h2
  have hprod : quadraticChar K (u ^ 2 - 1) = 1 := by
    rw [show u ^ 2 - 1 = (u + 1) * (u - 1) by ring, map_mul, ← he, ← pow_two]
    exact quadraticChar_sq_one hv
  have hns : quadraticChar K (1 - u ^ 2) = -1 := by
    rw [show 1 - u ^ 2 = -1 * (u ^ 2 - 1) by ring, map_mul, hm, hprod]
    ring
  have hn : 1 - u ^ 2 ≠ 0 := by
    intro h
    rw [h, quadraticChar_zero] at hns
    norm_num at hns
  have hc (z : K) : z ^ 2 - 4 * z + 4 * u ^ 2 ≠ 0 := by
    intro hz
    have hh := quadraticChar_neg_one_iff_not_isSquare.mp hns
    apply hh
    rw [isSquare_iff_exists_sq]
    refine ⟨(z - 2) / 2, ?_⟩
    field_simp
    linear_combination -hz
  let A := fun z : K => quadraticChar K ((u + 1) * z)
  let B := fun z : K => quadraticChar K (z ^ 2 - 4 * (u + 1) * z)
  let C := fun z : K => quadraticChar K (z ^ 2 - 4 * z + 4 * u ^ 2)
  let D := fun z : K => quadraticChar K (z ^ 2 + 4 * (u - 1) * z)
  have hC0 : C 0 = 1 := by
    dsimp [C]
    rw [show (0 : K) ^ 2 - 4 * 0 + 4 * u ^ 2 = (2 * u) ^ 2 by ring]
    exact quadraticChar_sq_one' (mul_ne_zero h2 hu)
  have hB (z : K) (hz : z ≠ 0) : B z = 0 → A z = 1 := by
    intro hb
    have hz' : z = 4 * (u + 1) := by
      have ht := quadraticChar_eq_zero_iff.mp hb
      have hf : z * (z - 4 * (u + 1)) = 0 := by linear_combination ht
      exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hz)
    dsimp [A]
    rw [hz', show (u + 1) * (4 * (u + 1)) = (2 * (u + 1)) ^ 2 by ring]
    exact quadraticChar_sq_one' (mul_ne_zero h2 hv)
  have hD (z : K) (hz : z ≠ 0) : D z = 0 → A z = -1 := by
    intro hd
    have hz' : z = -(4 * (u - 1)) := by
      have ht := quadraticChar_eq_zero_iff.mp hd
      have hf : z * (z + 4 * (u - 1)) = 0 := by linear_combination ht
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hf).resolve_left hz)
    dsimp [A]
    rw [hz', show (u + 1) * -(4 * (u - 1)) = -1 * (2 ^ 2 * (u ^ 2 - 1)) by ring,
      map_mul, map_mul, hm, quadraticChar_sq_one' h2, hprod]
    ring
  have hI (z : K) :
      8 * ((if z ≠ 0 ∧ A z = -1 ∧ B z = 1 ∧ C z = 1 then (1 : ℤ) else 0) +
        (if z ≠ 0 ∧ A z = 1 ∧ D z = 1 ∧ C z = 1 then (1 : ℤ) else 0)) =
      2 + B z + D z + 2 * C z - A z * B z + A z * D z +
        B z * C z + D z * C z - A z * B z * C z + A z * D z * C z -
        if z = 0 then 4 else 0 := by
    by_cases hz : z = 0
    · subst z
      simp [A, B, D, hC0]
    · have ha := quadraticChar_dichotomy (mul_ne_zero hv hz)
      have hb := quadraticChar_isQuadratic K (z ^ 2 - 4 * (u + 1) * z)
      have hd := quadraticChar_isQuadratic K (z ^ 2 + 4 * (u - 1) * z)
      have hcc := quadraticChar_dichotomy (hc z)
      have h1 := indicator_expansion (A z) (B z) (C z) ha hb hcc (hB z hz)
      have h2' := indicator_expansion (-A z) (D z) (C z)
        (by rcases ha with h | h <;> simp only [A] <;> rw [h] <;> norm_num) hd hcc
        (by intro h; rw [hD z hz h]; norm_num)
      simp only [hz, ne_eq, not_false_eq_true, true_and, ite_eq_right,
        neg_eq_iff_eq_neg, neg_neg] at h1 h2' ⊢
      linear_combination h1 + h2'
  have hcount : (Audit.A1633.countT u : ℤ) =
      ∑ z : K, ((if z ≠ 0 ∧ A z = -1 ∧ B z = 1 ∧ C z = 1 then (1 : ℤ) else 0) +
        (if z ≠ 0 ∧ A z = 1 ∧ D z = 1 ∧ C z = 1 then (1 : ℤ) else 0)) := by
    simp only [Audit.A1633.countT, Audit.A1633.countT1, Audit.A1633.countT2,
      Nat.cast_add, Finset.sum_add_distrib, A, B, C, D]
    simp_rw [character_identification]
    simp only [Finset.sum_boole]
  have hsum := congrArg (fun f : K → ℤ => ∑ z : K, f z) (funext hI)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← hcount, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  have sB : (∑ z : K, B z) = -1 := by
    have hd : (-(4 * (u + 1))) ^ 2 - 4 * (0 : K) ≠ 0 := by
      simpa using pow_ne_zero 2 (neg_ne_zero.mpr (mul_ne_zero h4 hv))
    simpa only [B, add_zero, neg_mul, sub_eq_add_neg] using
      sum_monic_quadratic hK (-(4 * (u + 1))) 0 hd
  have sD : (∑ z : K, D z) = -1 := by
    have hd : (4 * (u - 1)) ^ 2 - 4 * (0 : K) ≠ 0 := by
      simpa using pow_ne_zero 2 (mul_ne_zero h4 hw)
    simpa only [D, add_zero] using sum_monic_quadratic hK (4 * (u - 1)) 0 hd
  have sC : (∑ z : K, C z) = -1 := by
    have hd : (-4 : K) ^ 2 - 4 * (4 * u ^ 2) ≠ 0 := by
      rw [show (-4 : K) ^ 2 - 4 * (4 * u ^ 2) = 4 ^ 2 * (1 - u ^ 2) by ring]
      exact mul_ne_zero (pow_ne_zero 2 h4) hn
    simpa only [C, neg_mul, sub_eq_add_neg] using sum_monic_quadratic hK (-4) (4 * u ^ 2) hd
  have e0 : quadraticChar K (-(4 * (u + 1) ^ 2)) = -1 := by
    rw [show -(4 * (u + 1) ^ 2) = -1 * (2 * (u + 1)) ^ 2 by ring,
      map_mul, hm, quadraticChar_sq_one' (mul_ne_zero h2 hv), mul_one]
  have e1 : quadraticChar K (4 * (u ^ 2 - 1)) = 1 := by
    rw [show (4 : K) = 2 ^ 2 by ring, map_mul, quadraticChar_sq_one' h2, hprod, one_mul]
  have sAB : (∑ z : K, A z * B z) = 1 := by
    have heq (z : K) : A z * B z =
        quadraticChar K (z ^ 2 * ((u + 1) * z - 4 * (u + 1) ^ 2)) := by
      dsimp [A, B]
      rw [← map_mul]
      congr 1
      ring
    simp_rw [heq]
    rw [square_factor_sum]
    have hs : (∑ z : K, quadraticChar K ((u + 1) * z - 4 * (u + 1) ^ 2)) = 0 := by
      rw [show (fun z : K => quadraticChar K ((u + 1) * z - 4 * (u + 1) ^ 2)) =
        (fun z : K => quadraticChar K ((u + 1) * z + -(4 * (u + 1) ^ 2))) by simp only [sub_eq_add_neg],
        affine_sum (quadraticChar K) _ _ hv, quadraticChar_sum_zero hK]
    rw [hs]
    simp only [mul_zero, zero_sub, e0]
    norm_num
  have sAD : (∑ z : K, A z * D z) = -1 := by
    have heq (z : K) : A z * D z =
        quadraticChar K (z ^ 2 * ((u + 1) * z + 4 * (u ^ 2 - 1))) := by
      dsimp [A, D]
      rw [← map_mul]
      congr 1
      ring
    simp_rw [heq]
    rw [square_factor_sum, affine_sum (quadraticChar K) _ _ hv,
      quadraticChar_sum_zero hK]
    simpa using congrArg Neg.neg e1
  have sBC : (∑ z : K, B z * C z) = Audit.A1633.gamma1 u - 1 := by
    dsimp [B, C]
    simp_rw [← map_mul]
    rw [quartic_sum hK u hu hv hn]
    simp only [Audit.A1633.gamma1, character_identification]
  have hv' : -u + 1 ≠ 0 := by
    rw [show -u + 1 = -(u - 1) by ring]
    exact neg_ne_zero.mpr hw
  have hn' : 1 - (-u) ^ 2 ≠ 0 := by simpa using hn
  have sDC : (∑ z : K, D z * C z) = Audit.A1633.gamma1 (-u) - 1 := by
    have heq (z : K) : D z * C z = quadraticChar K
        ((z ^ 2 - 4 * (-u + 1) * z) * (z ^ 2 - 4 * z + 4 * (-u) ^ 2)) := by
      dsimp [D, C]
      rw [← map_mul]
      congr 1
      ring
    simp_rw [heq]
    rw [quartic_sum hK (-u) (neg_ne_zero.mpr hu) hv' hn']
    simp only [Audit.A1633.gamma1, character_identification]
  have ez : quadraticChar K ((u + 1) * (0 - 4 * (u + 1)) *
      ((0 : K) ^ 2 - 4 * 0 + 4 * u ^ 2)) = -1 := by
    rw [show (u + 1) * (0 - 4 * (u + 1)) *
      ((0 : K) ^ 2 - 4 * 0 + 4 * u ^ 2) = -1 * (4 * u * (u + 1)) ^ 2 by ring,
      map_mul, hm, quadraticChar_sq_one' (mul_ne_zero (mul_ne_zero h4 hu) hv), mul_one]
  have sABC : (∑ z : K, A z * B z * C z) = Audit.A1633.gamma2 u + 1 := by
    have heq (z : K) : A z * B z * C z = quadraticChar K
        (z ^ 2 * ((u + 1) * (z - 4 * (u + 1)) * (z ^ 2 - 4 * z + 4 * u ^ 2))) := by
      dsimp [A, B, C]
      rw [← map_mul, ← map_mul]
      congr 1
      ring
    simp_rw [heq]
    rw [square_factor_sum, ez]
    simp only [Audit.A1633.gamma2, character_identification]
    rw [sub_neg_eq_add]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    congr 1
    ring
  have hsign : quadraticChar K (u + 1) = -quadraticChar K (-u + 1) := by
    rw [show -u + 1 = -1 * (u - 1) by ring, map_mul, hm, ← he]
    ring
  have ez' : quadraticChar K ((-u + 1) * (0 - 4 * (-u + 1)) *
      ((0 : K) ^ 2 - 4 * 0 + 4 * (-u) ^ 2)) = -1 := by
    rw [show (-u + 1) * (0 - 4 * (-u + 1)) *
      ((0 : K) ^ 2 - 4 * 0 + 4 * (-u) ^ 2) = -1 * (4 * (-u) * (-u + 1)) ^ 2 by ring,
      map_mul, hm, quadraticChar_sq_one'
        (mul_ne_zero (mul_ne_zero h4 (neg_ne_zero.mpr hu)) hv'), mul_one]
  have sADC : (∑ z : K, A z * D z * C z) = -Audit.A1633.gamma2 (-u) - 1 := by
    have heq (z : K) : A z * D z * C z = -quadraticChar K
        (z ^ 2 * ((-u + 1) * (z - 4 * (-u + 1)) * (z ^ 2 - 4 * z + 4 * (-u) ^ 2))) := by
      dsimp [A, D, C]
      rw [map_mul, hsign]
      rw [show z ^ 2 + 4 * (u - 1) * z = z * (z - 4 * (-u + 1)) by ring]
      simp only [map_mul, map_pow, neg_sq]
      ring
    simp_rw [heq]
    rw [Finset.sum_neg_distrib, square_factor_sum, ez']
    have hg : (∑ z : K, quadraticChar K
        ((-u + 1) * (z - 4 * (-u + 1)) * (z ^ 2 - 4 * z + 4 * (-u) ^ 2))) =
        Audit.A1633.gamma2 (-u) := by
      simp only [Audit.A1633.gamma2, character_identification]
      apply Finset.sum_congr rfl
      intro z hz
      congr 1
      ring
    rw [hg]
    ring
  linarith

theorem solution : Audit.A1633.claim_20 := by
  classical
  intro K _ _ p n hp hn hcard hmod hsize u hu
  have hK : ringChar K ≠ 2 := by
    intro h
    have ht := FiniteField.even_card_of_char_two h
    rw [hcard] at ht
    omega
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have hm : quadraticChar K (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff]
    simp only [hcard, hmod, ne_eq, not_true_eq_false, not_false_eq_true]
  have he : quadraticChar K (u + 1) = quadraticChar K (u - 1) := by
    simpa only [Audit.A1633.setU1, Finset.mem_filter, Finset.mem_univ,
      true_and, character_identification] using hu
  have hv : u + 1 ≠ 0 := by
    intro h
    have hz : u - 1 = 0 := quadraticChar_eq_zero_iff.mp
      (he.symm.trans (by rw [h, quadraticChar_zero]))
    apply h2
    linear_combination h - hz
  have hw : u - 1 ≠ 0 := by
    intro h
    have hz : u + 1 = 0 := quadraticChar_eq_zero_iff.mp
      (he.trans (by rw [h, quadraticChar_zero]))
    apply h2
    linear_combination hz - h
  have hz : u ≠ 0 := by
    intro h
    rw [h, zero_add, zero_sub, map_one, hm] at he
    norm_num at he
  have hf := count_formula hK hm u hz hv hw he
  simpa only [hcard, Nat.cast_pow] using hf

end Sub.S2191
