import Mathlib
import Audit.A2494

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10676

/-
原文式（15）中 λ 对应 a。da a x r 是将 logD a 除去一个 X 后取 r 次幂，
再乘 (1+X)^x。取 x = 0、r = 1 后，eg (da a 0 1) n 即原文的 D_{n,λ}。
logD 0 是 exp(X)−1 的复合逆，编码普通对数 log(1+X)。
conn (logD 0) (n+1) (j+1) 是 log(1+X)^m / m! 在 n+1 阶的指数型系数，
即带符号第一类 Stirling 数 S₁(n+1,m)。这里 m = j+1，把原文的 m = 1,…,n+1
改写成 j = 0,…,n。下面用形式幂级数证明式（17），a = 0 时直接用复合逆恒等式。
-/

open PowerSeries

-- 由广义二项式系数的递推关系求导。
lemma binP_differential (a : ℝ) :
    derivative (Audit.A2494.binP a) * (1 + X) = C a * Audit.A2494.binP a := by
  have hd : derivative (Audit.A2494.binP a) = C a * Audit.A2494.binP (a - 1) := by
    ext n
    rw [coeff_derivative, coeff_C_mul, Audit.A2494.binP, Audit.A2494.binP,
      binomialSeries_coeff, binomialSeries_coeff, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      mul_comm (Ring.choose a (n + 1))]
    simpa [nsmul_eq_mul, Ring.choose_one_right] using
      (Ring.choose_smul_choose a (n := n + 1) (k := 1) (Nat.succ_pos n))
  have h1 : Audit.A2494.binP 1 = 1 + X := by
    simpa [Audit.A2494.binP] using (binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  rw [hd, mul_assoc, ← h1]
  unfold Audit.A2494.binP
  rw [← binomialSeries_add, sub_add_cancel]

lemma subst_deltaE_zero_one : (1 : ℝ⟦X⟧).subst (Audit.A2494.deltaE 0) = 1 := by
  simpa using (subst_pow (Audit.A2494.hsE 0) (X : ℝ⟦X⟧) 0)

-- 代入 exp(X)−1 后，链式法则恰好给出因子 1 + (exp(X)−1)。
lemma degE_zero_differential (a : ℝ) :
    derivative (Audit.A2494.degE 0 a) = C a * Audit.A2494.degE 0 a := by
  have hd : derivative (Audit.A2494.deltaE 0) = 1 + Audit.A2494.deltaE 0 := by
    rw [Audit.A2494.del0, map_sub, derivative_exp, derivative_one, sub_zero, add_sub_cancel]
  have h := congrArg (PowerSeries.subst (Audit.A2494.deltaE 0)) (binP_differential a)
  rw [subst_mul (Audit.A2494.hsE 0), subst_add (Audit.A2494.hsE 0), subst_deltaE_zero_one,
    subst_X (Audit.A2494.hsE 0), subst_mul (Audit.A2494.hsE 0), subst_C] at h
  rw [Audit.A2494.degE, derivative_subst (Audit.A2494.hsE 0), hd]
  exact h

-- 常数项为 1，逐次取系数得到 exp(aX) 的指数型系数。
lemma eg_degE_zero (a : ℝ) (n : ℕ) :
    Audit.A2494.eg (Audit.A2494.degE 0 a) n = a ^ n := by
  induction n with
  | zero =>
    have h : constantCoeff (Audit.A2494.degE 0 a) = 1 := by
      exact (constantCoeff_subst_of_constantCoeff_zero (Audit.A2494.delZ 0)
        (Audit.A2494.binP a)).trans (by rw [Audit.A2494.binZ, map_one])
    simp [Audit.A2494.eg, h]
  | succ n ih =>
    have h := congrArg (coeff n) (degE_zero_differential a)
    rw [coeff_derivative, coeff_C_mul] at h
    rw [pow_succ, ← ih, Audit.A2494.eg, Audit.A2494.eg, Nat.factorial_succ]
    push_cast
    linear_combination (n.factorial : ℝ) * h

-- a 非零时取 (exp(aX)−1)/a，零参数时复合的结果是 X。
lemma eg_logD_deltaE_succ (a : ℝ) (n : ℕ) :
    Audit.A2494.eg ((Audit.A2494.logD a).subst (Audit.A2494.deltaE 0)) (n+1) = a ^ n := by
  by_cases ha : a = 0
  · subst a
    rw [Audit.A2494.leInv]
    cases n <;> simp [Audit.A2494.eg, coeff_X]
  rw [Audit.A2494.logD, ite_eq_right ha, Audit.A2494.splitLog, subst_mul (Audit.A2494.hsE 0),
    subst_C, subst_sub (Audit.A2494.hsE 0), subst_deltaE_zero_one]
  change Audit.A2494.eg (C a⁻¹ * (Audit.A2494.degE 0 a - 1)) (n+1) = _
  have h := eg_degE_zero a (n+1)
  rw [Audit.A2494.eg] at h
  rw [Audit.A2494.eg, coeff_C_mul, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_zero,
    mul_left_comm, h, pow_succ', inv_mul_cancel_left₀ ha]

-- 对照式（17）的分母 (n+1)!，把级数识别为多重情形中 k = 1 的核乘 X。
lemma logD_deltaE_kernel (a : ℝ) :
    (Audit.A2494.logD a).subst (Audit.A2494.deltaE 0) = X * Audit.A2494.kernelK a 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_X, zero_mul]
    exact (constantCoeff_subst_of_constantCoeff_zero (Audit.A2494.delZ 0)
      (Audit.A2494.logD a)).trans (by rw [Audit.A2494.logZ, map_zero])
  | succ n =>
    have hn : ((n+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    apply mul_left_cancel₀ hn
    change Audit.A2494.eg _ (n+1) = Audit.A2494.eg _ (n+1)
    rw [eg_logD_deltaE_succ, Audit.A2494.egShift, Audit.A2494.egK, zpow_one]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

-- 代回普通对数，并将两边的系数下移一位。
lemma da_eq_multiD_one (a : ℝ) : Audit.A2494.da a 0 1 = Audit.A2494.multiD a 1 := by
  have h0 : Audit.A2494.binP 0 = 1 := by simp [Audit.A2494.binP, binomialSeries_zero]
  rw [Audit.A2494.da, h0, pow_one, mul_one, Audit.A2494.multiD, ← logD_deltaE_kernel,
    subst_comp_subst_apply (Audit.A2494.hsE 0) (Audit.A2494.hsL 0), Audit.A2494.elInv, X_subst]

theorem prove_claim_2 : Audit.A2494.claim_2 := by
  intro a n
  rw [da_eq_multiD_one]
  simpa only [sub_self, zpow_zero, div_one] using (Audit.A2494.prove_claim_6 a 1 n)

end Sub.S10676
