import Audit.A5220
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5320

open Audit.A5220
open scoped BigOperators Topology

private noncomputable def T (i m : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ (m - ℓ) * (m.choose ℓ : ℝ) * (ℓ ^ i : ℝ)

private lemma qiS_eq_T (i m : ℕ) : qiS i m = (1 / (m.factorial : ℝ)) * T i m := by
  rfl

private lemma alt_choose_real (n : ℕ) :
    (∑ ℓ ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - ℓ) * (n.choose ℓ : ℝ)) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hInt := Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
    have hc :
        (∑ ℓ ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ (n + 1 - ℓ) * ((n + 1).choose ℓ : ℝ)) =
        ∑ r ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ r * ((n + 1).choose r : ℝ) := by
      rw [← Finset.sum_range_reflect
        (fun r => (-1 : ℝ) ^ r * ((n + 1).choose r : ℝ)) (n + 2)]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ n + 1 := by
        simp only [Finset.mem_range] at hr
        omega
      have hsub : n + 2 - 1 - r = n + 1 - r := by omega
      rw [hsub]
      congr 2
      exact (Nat.choose_symm hr').symm
    rw [hc]
    simpa using (show (∑ r ∈ Finset.range (n + 2),
      (-1 : ℝ) ^ r * ((n + 1).choose r : ℝ)) = 0 by exact_mod_cast hInt)

private lemma qiS_zero_zero : qiS 0 0 = 1 := by
  unfold qiS
  norm_num

private lemma qiS_succ_zero (i : ℕ) : qiS (i + 1) 0 = 0 := by
  unfold qiS
  simp

private lemma qiS_zero_succ (m : ℕ) : qiS 0 (m + 1) = 0 := by
  rw [qiS_eq_T]
  simp [T, alt_choose_real]

private lemma qiS_one_succ (m : ℕ) :
    qiS 1 (m + 1) = if m = 0 then 1 else 0 := by
  cases m with
  | zero =>
    unfold qiS
    norm_num [Finset.sum_range_succ]
  | succ n =>
    have hchoose (l : ℕ) :
        (((n + 2).choose (l + 1) : ℕ) : ℝ) * (l + 1 : ℝ) =
          (n + 2 : ℝ) * (((n + 1).choose l : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (n + 1) l).symm
    have hT : T 1 (n + 2) = 0 := by
      unfold T
      simp_rw [Finset.sum_range_succ'
        (fun l => (-1 : ℝ) ^ (n + 2 - l) * (((n + 2).choose l : ℕ) : ℝ) *
          (l : ℝ) ^ 1) (n + 2)]
      have hpow : (0 : ℝ) ^ 1 = 0 := by simp
      simp only [Nat.cast_zero, hpow, mul_one, mul_zero, add_zero]
      calc
        _ = (n + 2 : ℝ) *
            ∑ l ∈ Finset.range (n + 2),
              (-1 : ℝ) ^ (n + 1 - l) * (((n + 1).choose l : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          have hsub : n + 2 - (l + 1) = n + 1 - l := by omega
          rw [hsub]
          simp only [pow_one]
          push_cast
          linear_combination (-1 : ℝ) ^ (n + 1 - l) * hchoose l
        _ = 0 := by rw [alt_choose_real]; simp
    rw [qiS_eq_T, hT]
    simp

private lemma T_succ_succ (i n : ℕ) :
    T (i + 2) (n + 1) = (n + 1 : ℝ) * (T (i + 1) (n + 1) + T (i + 1) n) := by
  have hchoose (l : ℕ) :
      (((n + 1).choose (l + 1) : ℕ) : ℝ) * (l + 1 : ℝ) =
        (n + 1 : ℝ) * ((n.choose l : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n l).symm
  have hU :
      T (i + 2) (n + 1) =
        (n + 1 : ℝ) *
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * ((l + 1 : ℕ) ^ (i + 1) : ℝ) := by
    unfold T
    simp_rw [Finset.sum_range_succ'
      (fun l => (-1 : ℝ) ^ (n + 1 - l) * (((n + 1).choose l : ℕ) : ℝ) *
        (l : ℝ) ^ (i + 2)) (n + 1)]
    have hpow : (0 : ℝ) ^ (i + 2) = 0 := by simp
    simp only [Nat.cast_zero, hpow, mul_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hsub : n + 1 - (l + 1) = n - l := by omega
    rw [hsub]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    calc
      _ = ((-1 : ℝ) ^ (n - l) *
          ((((n + 1).choose (l + 1) : ℕ) : ℝ) * (l + 1 : ℝ))) *
          ((l + 1 : ℕ) : ℝ) ^ (i + 1) := by push_cast; ring
      _ = ((-1 : ℝ) ^ (n - l) *
          ((n + 1 : ℝ) * ((n.choose l : ℕ) : ℝ))) *
          ((l + 1 : ℕ) : ℝ) ^ (i + 1) := by rw [hchoose l]
      _ = _ := by push_cast; ring
  have hfirst : T (i + 1) (n + 1) =
      ∑ l ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n + 1 - (l + 1)) * (((n + 1).choose (l + 1) : ℕ) : ℝ) *
          (((l + 1) ^ (i + 1) : ℕ) : ℝ) := by
    unfold T
    simp_rw [Finset.sum_range_succ'
      (fun l => (-1 : ℝ) ^ (n + 1 - l) * (((n + 1).choose l : ℕ) : ℝ) *
        (l : ℝ) ^ (i + 1)) (n + 1)]
    have hpow : (0 : ℝ) ^ (i + 1) = 0 := by simp
    simp only [Nat.cast_zero, hpow, mul_zero, add_zero, Nat.cast_pow]
  have hV :
      T (i + 1) (n + 1) + T (i + 1) n =
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * ((l + 1 : ℕ) ^ (i + 1) : ℝ) := by
    rw [hfirst]
    have hT0 : T (i + 1) n =
        ∑ l ∈ Finset.range n,
          (-1 : ℝ) ^ (n - (l + 1)) * (n.choose (l + 1) : ℝ) *
            (((l + 1) ^ (i + 1) : ℕ) : ℝ) := by
      unfold T
      simp_rw [Finset.sum_range_succ'
        (fun l => (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * (l : ℝ) ^ (i + 1)) n]
      have hpow : (0 : ℝ) ^ (i + 1) = 0 := by simp
      simp only [Nat.cast_zero, hpow, mul_zero, add_zero, Nat.cast_pow]
    have hT0' : T (i + 1) n =
        ∑ l ∈ Finset.range (n + 1),
          -((-1 : ℝ) ^ (n - l) * (n.choose (l + 1) : ℝ) *
            (((l + 1) ^ (i + 1) : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      have hzlast : -((-1 : ℝ) ^ (n - n) * (n.choose (n + 1) : ℝ) *
          (((n + 1) ^ (i + 1) : ℕ) : ℝ)) = 0 := by simp
      rw [hzlast, add_zero, hT0]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' : l < n := by simpa using hl
      have hsub : n - l = (n - (l + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hT0', ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have hsub : n + 1 - (l + 1) = n - l := by
      omega
    rw [hsub, Nat.choose_succ_succ]
    push_cast
    ring
  rw [hU, hV]

private lemma qiS_succ_succ (i m : ℕ) (hm : 0 < m) :
    qiS (i + 2) m = (m : ℝ) * qiS (i + 1) m + qiS (i + 1) (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [qiS_eq_T, qiS_eq_T, qiS_eq_T, T_succ_succ]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_succ, Nat.succ_sub_one]
  field_simp

private lemma qiS_one_right (i : ℕ) : qiS (i + 1) 1 = 1 := by
  induction i with
  | zero =>
    unfold qiS
    norm_num [Finset.sum_range_succ]
  | succ i ih =>
    rw [qiS_succ_succ i 1 (by omega)]
    simp [ih, qiS_succ_zero]

private lemma qiS_eq_zero_of_lt {i m : ℕ} (h : i < m) : qiS i m = 0 := by
  induction i generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m => exact qiS_zero_succ m
  | succ i ih =>
    cases i with
    | zero =>
      cases m with
      | zero => omega
      | succ m =>
        have hne : m ≠ 0 := by omega
        simpa [qiS_one_succ m, hne]
    | succ i =>
      cases m with
      | zero => omega
      | succ m =>
        rw [qiS_succ_succ i (m + 1) (by omega)]
        simp only [Nat.add_sub_cancel]
        have h1 : i + 1 < m + 1 := by omega
        have h2 : i + 1 < m := by omega
        rw [ih h1, ih h2]
        ring

private lemma qiLambda_zero (i : ℕ) : qiLambda i 0 = 0 := by
  simp [qiLambda, qiS_succ_zero]

private lemma qiMu_zero (i : ℕ) : qiMu i 0 = 0 := by
  simp [qiMu, qiS_succ_zero]

private lemma qiLambda_succ_succ (i n : ℕ) :
    qiLambda (i + 1) (n + 1) =
      -((n + 1 : ℕ) : ℝ) * qiLambda i (n + 1) - (n : ℝ) * qiLambda i n := by
  cases n with
  | zero => simp [qiLambda, qiS_one_right, qiS_succ_zero, pow_succ]
  | succ n =>
    rw [qiLambda, qiLambda, qiLambda, qiS_succ_succ i (n + 2) (by omega)]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_succ, Nat.succ_sub_one, pow_succ]
    ring

private lemma qiMu_succ_succ (i n : ℕ) :
    qiMu (i + 1) (n + 1) =
      ((n + 1 : ℕ) : ℝ) * qiMu i (n + 1) - (n : ℝ) * qiMu i n := by
  cases n with
  | zero => simp [qiMu, qiS_one_right, qiS_succ_zero]
  | succ n =>
    rw [qiMu, qiMu, qiMu, qiS_succ_succ i (n + 2) (by omega)]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_succ, Nat.succ_sub_one, pow_succ]
    ring

private lemma exp_sub_one_ne_zero {t : ℝ} (ht : t ≠ 0) : Real.exp t - 1 ≠ 0 := by
  intro h
  apply ht
  exact (Real.exp_eq_one_iff t).mp (sub_eq_zero.mp h)

private lemma one_sub_exp_neg_ne_zero {t : ℝ} (ht : t ≠ 0) :
    1 - Real.exp (-t) ≠ 0 := by
  intro h
  apply ht
  have he : Real.exp (-t) = 1 := (sub_eq_zero.mp h).symm
  have hz : -t = 0 := (Real.exp_eq_one_iff (-t)).mp he
  linarith

private lemma qiF_hasDerivAt (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt qiF (-(qiF t + qiF t ^ 2)) t := by
  have hx := exp_sub_one_ne_zero ht
  have h := ((Real.hasDerivAt_exp t).sub_const 1).inv hx
  convert h using 1
  · ext s
    rfl
  · unfold qiF
    have he : Real.exp t = (Real.exp t - 1) + 1 := by ring
    rw [he]
    field_simp [hx]
    ring

private lemma qiG_hasDerivAt (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt qiG (qiG t - qiG t ^ 2) t := by
  have hy := one_sub_exp_neg_ne_zero ht
  have hbase : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
    simpa using ((hasDerivAt_neg t).exp.const_sub 1)
  have h := hbase.inv hy
  convert h using 1
  · ext s
    rfl
  · unfold qiG
    have he : Real.exp (-t) = 1 - (1 - Real.exp (-t)) := by ring
    rw [he]
    field_simp [hy]
    ring

private lemma qiF_pow_hasDerivAt (m : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s => (qiF s) ^ m)
      (-(m : ℝ) * ((qiF t) ^ m + (qiF t) ^ (m + 1))) t := by
  cases m with
  | zero => simpa using (hasDerivAt_const t (1 : ℝ))
  | succ m =>
    have h := (qiF_hasDerivAt t ht).pow (m + 1)
    convert h using 1
    simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

private lemma qiG_pow_hasDerivAt (m : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s => (qiG s) ^ m)
      ((m : ℝ) * ((qiG t) ^ m - (qiG t) ^ (m + 1))) t := by
  cases m with
  | zero => simpa using (hasDerivAt_const t (1 : ℝ))
  | succ m =>
    have h := (qiG_hasDerivAt t ht).pow (m + 1)
    convert h using 1
    simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

private lemma sum_range_eq_Icc (f : ℕ → ℝ) (n : ℕ) (h0 : f 0 = 0) :
    (∑ m ∈ Finset.range (n + 1), f m) = ∑ m ∈ Finset.Icc 1 n, f m := by
  rw [Finset.sum_range_succ']
  rw [h0, add_zero]
  symm
  calc
    (∑ m ∈ Finset.Icc 1 n, f m) = ∑ m ∈ Finset.Ico 1 (n + 1), f m := by
      congr 1
    _ = ∑ m ∈ Finset.range n, f (1 + m) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
    _ = ∑ m ∈ Finset.range n, f (m + 1) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Nat.add_comm]

private lemma sum_pow_deriv_step (A B : ℝ) (c : ℕ → ℕ → ℝ) (x : ℝ) (i : ℕ)
    (hzero : ∀ j, c j 0 = 0)
    (htop : c i (i + 2) = 0)
    (hrec : ∀ m, c (i + 1) m =
      A * (m : ℝ) * c i m + B * ((m : ℝ) - 1) * c i (m - 1)) :
    (∑ m ∈ Finset.range (i + 2),
      c i m * (A * (m : ℝ) * x ^ m + B * (m : ℝ) * x ^ (m + 1))) =
      ∑ m ∈ Finset.range (i + 3), c (i + 1) m * x ^ m := by
  let g : ℕ → ℝ := fun m => c i (m - 1) * (B * ((m : ℝ) - 1) * x ^ m)
  have hg0 : g 0 = 0 := by simp [g, hzero]
  have hS1 :
      (∑ m ∈ Finset.range (i + 2), c i m * (A * (m : ℝ) * x ^ m)) =
        ∑ m ∈ Finset.range (i + 3), c i m * (A * (m : ℝ) * x ^ m) := by
    symm
    rw [Finset.sum_range_succ]
    simp [htop]
  have hS2 :
      (∑ m ∈ Finset.range (i + 2), c i m * (B * (m : ℝ) * x ^ (m + 1))) =
        ∑ m ∈ Finset.range (i + 3), g m := by
    calc
      _ = ∑ m ∈ Finset.range (i + 2), g (m + 1) := by
        apply Finset.sum_congr rfl
        intro m hm
        simp [g, Nat.cast_add, Nat.cast_one]
      _ = ∑ m ∈ Finset.range (i + 3), g m := by
        symm
        rw [Finset.sum_range_succ']
        simp [hg0]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, hS1, hS2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [hrec m]
  dsimp [g]
  push_cast
  ring

private lemma iteratedDeriv_qiF_eq_sum_range (i : ℕ) (t : ℝ) (ht : t ≠ 0) :
    iteratedDeriv i qiF t =
      ∑ m ∈ Finset.range (i + 2), qiLambda i m * (qiF t) ^ m := by
  induction i generalizing t with
  | zero =>
    simp [qiLambda, qiS_one_right, qiS_succ_zero, qiLambda_zero, Finset.sum_range_succ]
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv i qiF =ᶠ[𝓝 t]
        (fun s => ∑ m ∈ Finset.range (i + 2), qiLambda i m * (qiF s) ^ m) := by
      filter_upwards [eventually_ne_nhds ht] with s hs
      exact ih s hs
    rw [hEq.deriv_eq]
    have hder := HasDerivAt.fun_sum (u := Finset.range (i + 2))
      (fun m hm => (qiF_pow_hasDerivAt m t ht).const_mul (qiLambda i m))
    rw [hder.deriv]
    have hrec : ∀ m, qiLambda (i + 1) m =
        (-1 : ℝ) * (m : ℝ) * qiLambda i m +
          (-1 : ℝ) * ((m : ℝ) - 1) * qiLambda i (m - 1) := by
      intro m
      cases m with
      | zero => simp [qiLambda_zero]
      | succ n =>
        simpa [Nat.cast_succ, Nat.add_sub_cancel, sub_eq_add_neg] using
          qiLambda_succ_succ i n
    have htop : qiLambda i (i + 2) = 0 := by
      simp [qiLambda, qiS_eq_zero_of_lt (by omega : i + 1 < i + 2)]
    convert sum_pow_deriv_step (-1) (-1) qiLambda (qiF t) i
      qiLambda_zero htop hrec using 1
    apply Finset.sum_congr rfl
    intro m hm
    ring

private lemma iteratedDeriv_qiG_eq_sum_range (i : ℕ) (t : ℝ) (ht : t ≠ 0) :
    iteratedDeriv i qiG t =
      ∑ m ∈ Finset.range (i + 2), qiMu i m * (qiG t) ^ m := by
  induction i generalizing t with
  | zero =>
    simp [qiMu, qiS_one_right, qiS_succ_zero, qiMu_zero, Finset.sum_range_succ]
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv i qiG =ᶠ[𝓝 t]
        (fun s => ∑ m ∈ Finset.range (i + 2), qiMu i m * (qiG s) ^ m) := by
      filter_upwards [eventually_ne_nhds ht] with s hs
      exact ih s hs
    rw [hEq.deriv_eq]
    have hder := HasDerivAt.fun_sum (u := Finset.range (i + 2))
      (fun m hm => (qiG_pow_hasDerivAt m t ht).const_mul (qiMu i m))
    rw [hder.deriv]
    have hrec : ∀ m, qiMu (i + 1) m =
        (1 : ℝ) * (m : ℝ) * qiMu i m +
          (-1 : ℝ) * ((m : ℝ) - 1) * qiMu i (m - 1) := by
      intro m
      cases m with
      | zero => simp [qiMu_zero]
      | succ n =>
        simpa [Nat.cast_succ, Nat.add_sub_cancel, sub_eq_add_neg] using
          qiMu_succ_succ i n
    have htop : qiMu i (i + 2) = 0 := by
      simp [qiMu, qiS_eq_zero_of_lt (by omega : i + 1 < i + 2)]
    convert sum_pow_deriv_step 1 (-1) qiMu (qiG t) i
      qiMu_zero htop hrec using 1
    apply Finset.sum_congr rfl
    intro m hm
    ring

private lemma qiG_eq_qiF_add_one (t : ℝ) (ht : t ≠ 0) :
    qiG t = qiF t + 1 := by
  unfold qiG qiF
  have hx := exp_sub_one_ne_zero ht
  rw [Real.exp_neg]
  field_simp [hx]
  ring

theorem prove_claim_5 : claim_5 := by
  intro i t ht
  rw [iteratedDeriv_qiF_eq_sum_range i t ht]
  unfold qiF
  simp_rw [inv_pow]
  apply sum_range_eq_Icc
  simp [qiLambda_zero]

theorem prove_claim_6 : claim_6 := by
  intro i hi t ht
  have hEq : qiG =ᶠ[𝓝 t] (fun s => 1 + qiF s) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    simpa [add_comm] using qiG_eq_qiF_add_one s hs
  have hderiv : iteratedDeriv i qiG t = iteratedDeriv i qiF t := by
    calc
      iteratedDeriv i qiG t = iteratedDeriv i (fun s => 1 + qiF s) t :=
        hEq.iteratedDeriv_eq i
      _ = iteratedDeriv i qiF t := iteratedDeriv_const_add hi 1
  rw [hderiv, iteratedDeriv_qiF_eq_sum_range i t ht]
  unfold qiF
  simp_rw [inv_pow]
  apply sum_range_eq_Icc
  simp [qiLambda_zero]

theorem prove_claim_7 : claim_7 := by
  intro i t ht
  rw [iteratedDeriv_qiG_eq_sum_range i t ht]
  unfold qiG
  simp_rw [inv_pow]
  apply sum_range_eq_Icc
  simp [qiMu_zero]

theorem prove_claim_8 : claim_8 := by
  intro i hi t ht
  have hEq : qiF =ᶠ[𝓝 t] (fun s => -1 + qiG s) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    have h := qiG_eq_qiF_add_one s hs
    linarith
  have hderiv : iteratedDeriv i qiF t = iteratedDeriv i qiG t := by
    calc
      iteratedDeriv i qiF t = iteratedDeriv i (fun s => -1 + qiG s) t :=
        hEq.iteratedDeriv_eq i
      _ = iteratedDeriv i qiG t := iteratedDeriv_const_add hi (-1)
  rw [hderiv, iteratedDeriv_qiG_eq_sum_range i t ht]
  unfold qiG
  simp_rw [inv_pow]
  apply sum_range_eq_Icc
  simp [qiMu_zero]

end Sub.S5320
