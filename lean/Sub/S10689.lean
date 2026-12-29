import Mathlib
import Audit.A2492

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10689

/-
第一合取支对应原文定理 2.2 的主恒等式，第二合取支对应紧随其后的
「In particular」特例，取 x = k。原文的 λ 对应本文件的 a，沿用原文前提 a ≠ 0。
按冻结模块的定义，conn (deltaE (a/2)) 编码第二类退化斯特林数 S_{2,λ/2}，
eg (degE a (x-k)) 在 n-l 处编码退化下降阶乘 (x-k)_{n-l,λ}。
求和下标 l 与原文的 l 一致，range (n+1) 恰遍历 0 至 n，包括两端。
原文取自然数阶 k。这里也涵盖 k = 0，此时零次幂为一，移位为零。
-/

open PowerSeries Finset

lemma substOne2492 {b : ℝ⟦X⟧} (hb : HasSubst b) :
    (1 : ℝ⟦X⟧).subst b = 1 := by
  rw [← coe_substAlgHom hb, map_one]

-- 指数取自然数时，由二项式定理直接得到二倍指数的换元公式。
lemma binDoubleNat (m : ℕ) :
    (Audit.A2492.binP m).subst (Audit.A2492.binP 2 - 1) =
      Audit.A2492.binP (m * (2 : ℝ)) := by
  have hs := HasSubst.of_constantCoeff_zero'
    (show constantCoeff (Audit.A2492.binP 2 - 1) = 0 by simp [Audit.A2492.binZ])
  rw [← Audit.A2492.binPow, show Audit.A2492.binP m = (1 + X)^m from
    binomialSeries_nat (R := ℝ) (A := ℝ) m, subst_pow hs, subst_add hs,
    substOne2492 hs, subst_X hs, add_sub_cancel]

-- 每阶指数生成系数都是指数的多项式。
lemma evalBinEG (p : Polynomial ℝ) (n : ℕ) (x : ℝ) :
    Polynomial.eval x (Polynomial.C (n.factorial : ℝ) * Ring.choose p n) =
      Audit.A2492.eg (Audit.A2492.binP (p.eval x)) n := by
  have h : Polynomial.eval x (Ring.choose p n) = Ring.choose (p.eval x) n :=
    Ring.map_choose (Polynomial.evalRingHom x) p n
  rw [Polynomial.eval_mul, Polynomial.eval_C, h, Audit.A2492.eg, Audit.A2492.binP,
    binomialSeries_coeff, smul_eq_mul, mul_one]

-- 固定次数后在所有自然数处比较多项式，将换元公式推广到实指数。
lemma binDouble (y : ℝ) :
    (Audit.A2492.binP y).subst (Audit.A2492.binP 2 - 1) =
      Audit.A2492.binP (y * 2) := by
  let b := Audit.A2492.binP 2 - 1
  have hb : constantCoeff b = 0 := by simp [b, Audit.A2492.binZ]
  ext n
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)
  let p : Polynomial ℝ := ∑ i ∈ range (n+1),
    Polynomial.C (i.factorial : ℝ) * Ring.choose Polynomial.X i *
      Polynomial.C (Audit.A2492.conn b n i)
  let q : Polynomial ℝ := Polynomial.C (n.factorial : ℝ) *
    Ring.choose (Polynomial.X * Polynomial.C (2 : ℝ)) n
  have hp (t : ℝ) : p.eval t = Audit.A2492.eg ((Audit.A2492.binP t).subst b) n := by
    rw [Audit.A2492.compEG _ _ hb, Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [Polynomial.eval_mul, Polynomial.eval_C, evalBinEG, Polynomial.eval_X]
  have hq (t : ℝ) : q.eval t = Audit.A2492.eg (Audit.A2492.binP (t * 2)) n := by
    rw [evalBinEG, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨m, rfl⟩
    change p.eval (m : ℝ) = q.eval (m : ℝ)
    rw [hp, hq, binDoubleNat]
  exact (hp y).symm.trans ((congrArg (Polynomial.eval y) he).trans (hq y))

lemma deltaZero2492 (a : ℝ) (ha : a ≠ 0) :
    constantCoeff (Audit.A2492.deltaE a) = 0 := by
  rw [Audit.A2492.deltaE, dite_eq_left ha, constantCoeff_substInvOfIsUnit]

lemma logDelta2492 (a : ℝ) (ha : a ≠ 0) :
    (Audit.A2492.logD a).subst (Audit.A2492.deltaE a) = X := by
  rw [Audit.A2492.deltaE, dite_eq_left ha,
    subst_substInvOfIsUnit_right _ (Audit.A2492.logZ a)]

-- 先变换退化对数，再复合其逆级数，得到原文中参数减半、变量加倍的恒等式。
lemma doubleDelta2492 (a : ℝ) (ha : a ≠ 0) :
    rescale (2 : ℝ) (Audit.A2492.deltaE (a/2)) =
      (Audit.A2492.binP 2 - 1).subst (Audit.A2492.deltaE a) := by
  let b := Audit.A2492.binP 2 - 1
  have hb : constantCoeff b = 0 := by simp [b, Audit.A2492.binZ]
  have hs := HasSubst.of_constantCoeff_zero' hb
  have hd := HasSubst.of_constantCoeff_zero' (deltaZero2492 a ha)
  have hlog : (Audit.A2492.logD (a/2)).subst b = C 2 * Audit.A2492.logD a := by
    have hc : (C ((a/2)⁻¹)).subst b = C ((a/2)⁻¹) := subst_C _
    rw [Audit.A2492.logD, subst_mul hs, hc, subst_sub hs, binDouble, substOne2492 hs,
      div_mul_cancel₀ a (by norm_num : (2 : ℝ) ≠ 0), Audit.A2492.logD, ← mul_assoc,
      ← map_mul, inv_div, div_eq_mul_inv]
  have hcomp : (Audit.A2492.logD (a/2)).subst (b.subst (Audit.A2492.deltaE a)) =
      C 2 * X := by
    have hc : (C (2 : ℝ)).subst (Audit.A2492.deltaE a) = C 2 := subst_C _
    rw [← subst_comp_subst_apply hs hd, hlog, subst_mul hd, hc, logDelta2492 a ha]
  have hbs : HasSubst (b.subst (Audit.A2492.deltaE a)) := by
    apply HasSubst.of_constantCoeff_zero'
    have h := constantCoeff_subst_of_constantCoeff_zero (a := Audit.A2492.deltaE a) (deltaZero2492 a ha) b
    rw [hb, map_zero] at h
    exact h
  have hhalf : a/2 ≠ 0 := div_ne_zero ha (by norm_num)
  have hinv : (Audit.A2492.deltaE (a/2)).subst (Audit.A2492.logD (a/2)) = X := by
    rw [Audit.A2492.deltaE, dite_eq_left hhalf,
      subst_substInvOfIsUnit_left _ (Audit.A2492.logZ (a/2))]
  rw [rescale_eq_subst, PowerSeries.smul_eq_C_mul, ← hcomp,
    ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (Audit.A2492.logZ (a/2))) hbs,
    hinv, subst_X hbs]

-- 在 x = k 处，用退化对数的 k 次幂消去生成函数的分母。
lemma starCancel2492 (a : ℝ) (ha : a ≠ 0) (k : ℕ) :
    Audit.A2492.logD a ^ k * Audit.A2492.starB a k k = (Audit.A2492.binP 2 - 1)^k := by
  have hb : constantCoeff (Audit.A2492.binP 1 - Audit.A2492.binP (-1)) = 0 := by
    simp [Audit.A2492.binZ]
  have he : Audit.A2492.logD a *
      (Audit.A2492.dropX (Audit.A2492.binP 1 - Audit.A2492.binP (-1)) * Audit.A2492.uD a) *
      Audit.A2492.binP 1 = Audit.A2492.binP 2 - 1 := by
    rw [mul_comm _ (Audit.A2492.uD a), ← mul_assoc, Audit.A2492.logCancel a ha,
      Audit.A2492.dropId hb, sub_mul, Audit.A2492.binAdd, Audit.A2492.binAdd,
      show (1 : ℝ) + 1 = 2 by norm_num, neg_add_cancel]
    simp [Audit.A2492.binP, binomialSeries_zero]
  have hk : Audit.A2492.binP k = Audit.A2492.binP 1 ^ k := by
    rw [Audit.A2492.binPow, mul_one]
  rw [Audit.A2492.starB, hk, ← mul_assoc, ← mul_pow, ← mul_pow, he]

-- 用乘以 X 的 k 次幂来表达移位，不需要给 X 取逆。
lemma starShift2492 (a : ℝ) (ha : a ≠ 0) (k : ℕ) :
    X ^ k * (Audit.A2492.starB a k k).subst (Audit.A2492.deltaE a) =
      rescale (2 : ℝ) (Audit.A2492.deltaE (a/2) ^ k) := by
  have hs := HasSubst.of_constantCoeff_zero' (deltaZero2492 a ha)
  have h := congrArg (PowerSeries.subst (Audit.A2492.deltaE a)) (starCancel2492 a ha k)
  rw [subst_mul hs, subst_pow hs, logDelta2492 a ha, subst_pow hs] at h
  rw [map_pow, doubleDelta2492 a ha]
  exact h

-- 读取第 n+k 项，阶乘的比值给出特例中的二项式系数。
lemma starCoeff2492 (a : ℝ) (ha : a ≠ 0) (k n : ℕ) :
    2^(n+k) * Audit.A2492.conn (Audit.A2492.deltaE (a/2)) (n+k) k =
      ((n+k).choose k : ℝ) *
        Audit.A2492.eg ((Audit.A2492.starB a k k).subst (Audit.A2492.deltaE a)) n := by
  have h := congrArg (coeff (n+k)) (starShift2492 a ha k)
  rw [coeff_X_pow_mul, coeff_rescale] at h
  have hf : ((n+k).factorial : ℝ) =
      ((n+k).choose k : ℝ) * k.factorial * n.factorial := by
    have ht := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at ht
    exact_mod_cast ht.symm
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold Audit.A2492.conn Audit.A2492.eg
  rw [h, hf]
  field_simp

theorem prove_claim_2 : Audit.A2492.claim_2 := by
  intro a ha k n x
  have hz := deltaZero2492 a ha
  constructor
  · -- 提取 x = k 的因子，对余下的退化指数作乘积卷积。
    have hx : Audit.A2492.starB a x k =
        Audit.A2492.starB a k k * Audit.A2492.binP (x-k) := by
      unfold Audit.A2492.starB
      rw [mul_assoc, Audit.A2492.binAdd, add_sub_cancel]
    rw [← Audit.A2492.compEG _ _ hz, hx, subst_mul (HasSubst.of_constantCoeff_zero' hz),
      Audit.A2492.mulEG]
    apply sum_congr rfl
    intro l _
    have hc : ((l+k).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left k l)).ne'
    have hl : Audit.A2492.eg ((Audit.A2492.starB a k k).subst (Audit.A2492.deltaE a)) l =
        2^(l+k) * Audit.A2492.conn (Audit.A2492.deltaE (a/2)) (l+k) k /
          ((l+k).choose k : ℝ) := by
      rw [eq_div_iff hc, starCoeff2492 a ha k l, mul_comm]
    rw [hl, Audit.A2492.degE]
    ring
  · rw [← Audit.A2492.compEG _ _ hz]
    exact starCoeff2492 a ha k n

end Sub.S10689
