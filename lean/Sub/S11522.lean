import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Audit.A10219

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11522

open Finset Audit.A10219

private lemma choose_mul_succ (N k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by
  by_cases hk : k ≤ N
  · have hnat : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
      have h1 := Nat.choose_succ_right_eq N k
      linarith
    exact_mod_cast hnat
  · have h1 : N < k := Nat.lt_of_not_ge hk
    have h2 : N < k + 1 := Nat.lt_succ_of_lt h1
    simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

private lemma binPoint_nonneg {N k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binPoint N k p := by
  unfold binPoint
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _))

private lemma sum_binPoint_eq_one (N : ℕ) (p : ℝ) :
    ∑ k ∈ range (N + 1), binPoint N k p = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro k _
  unfold binPoint
  ring

private lemma binPoint_ratio (N m k : ℕ) (hm : m ≤ N) (hk : k < N) :
    ((k + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) * binPoint N (k + 1) ((m : ℝ) / (N : ℝ)) =
      ((N - k : ℕ) : ℝ) * (m : ℝ) * binPoint N k ((m : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : 1 - (m : ℝ) / (N : ℝ) = ((N - m : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hm]; field_simp [hN0]
  have hnk : N - k = (N - (k + 1)) + 1 := by omega
  have hpow : (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - k) =
      (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - (k + 1)) * (((N - m : ℕ) : ℝ) / (N : ℝ)) := by
    rw [hnk, pow_succ]
  unfold binPoint
  rw [hq, pow_succ ((m : ℝ) / (N : ℝ)) k, hpow]
  have hch := choose_mul_succ N k
  calc
    ((k + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) *
        ((N.choose (k + 1) : ℝ) *
          (((m : ℝ) / (N : ℝ)) ^ k * ((m : ℝ) / (N : ℝ)) *
            (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - (k + 1))))
      = (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ)) *
          ((m : ℝ) * (((m : ℝ) / (N : ℝ)) ^ k *
            ((((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - (k + 1)) *
              (((N - m : ℕ) : ℝ) / (N : ℝ))))) := by
        field_simp [hN0]
    _ = (((N - k : ℕ) : ℝ) * (N.choose k : ℝ)) *
          ((m : ℝ) * (((m : ℝ) / (N : ℝ)) ^ k *
            ((((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - (k + 1)) *
              (((N - m : ℕ) : ℝ) / (N : ℝ))))) := by
        rw [hch]
    _ = ((N - k : ℕ) : ℝ) * (m : ℝ) *
          ((N.choose k : ℝ) *
            (((m : ℝ) / (N : ℝ)) ^ k *
              ((((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - (k + 1)) *
                (((N - m : ℕ) : ℝ) / (N : ℝ))))) := by ring

private lemma binPoint_pair_ge (N m : ℕ) (h2m : N ≤ 2 * m) (hmN : m < N) :
    ∀ j : ℕ, j < N - m →
      binPoint N (m + 1 + j) ((m : ℝ) / (N : ℝ)) ≤
        binPoint N (m - j) ((m : ℝ) / (N : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hrat := binPoint_ratio N m m hmN.le hmN
    simp only [Nat.sub_zero, add_zero] at hrat ⊢
    have hqpos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((m + 1 : ℕ) : ℝ) * binPoint N (m + 1) ((m : ℝ) / (N : ℝ)) =
        (m : ℝ) * binPoint N m ((m : ℝ) / (N : ℝ)) := by
      nlinarith
    have hnn : 0 ≤ binPoint N m ((m : ℝ) / (N : ℝ)) := by
      apply binPoint_nonneg
      · positivity
      · rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast hmN.le
    have hmp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hcast : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    nlinarith
  | succ j ih =>
    intro hj
    have hjlt : j < N - m := by omega
    have hih := ih hjlt
    have hjm : j + 1 ≤ m := by omega
    have hk1 : m - (j + 1) < N := by omega
    have hk2 : m + 1 + j < N := by omega
    have hr1 := binPoint_ratio N m (m - (j + 1)) hmN.le hk1
    have hr2 := binPoint_ratio N m (m + 1 + j) hmN.le hk2
    have hsub1 : m - (j + 1) + 1 = m - j := by omega
    have hsub2 : N - (m - (j + 1)) = (N - m) + j + 1 := by omega
    have hsub3 : N - (m + 1 + j) = (N - m) - (j + 1) := by omega
    have hadd1 : m + 1 + j + 1 = m + 1 + (j + 1) := by omega
    rw [hsub1, hsub2] at hr1
    rw [hadd1, hsub3] at hr2
    set p : ℝ := (m : ℝ) / (N : ℝ)
    set qR : ℝ := ((N - m : ℕ) : ℝ)
    set mR : ℝ := (m : ℝ)
    set jR : ℝ := (j : ℝ)
    have hq_le_m : qR ≤ mR := by
      change ((N - m : ℕ) : ℝ) ≤ (m : ℝ)
      exact_mod_cast (show N - m ≤ m by omega)
    have hq_pos : 0 < qR := Nat.cast_pos.mpr (by omega)
    have hm_pos : 0 < mR := Nat.cast_pos.mpr (by omega)
    have hc1 : ((m - j : ℕ) : ℝ) = mR - jR := by
      rw [Nat.cast_sub (by omega)]
    have hc2 : (((N - m) + j + 1 : ℕ) : ℝ) = qR + jR + 1 := by push_cast; ring
    have hc3 : (((m + 1 + (j + 1)) : ℕ) : ℝ) = mR + jR + 2 := by push_cast; ring
    have hc4 : (((N - m) - (j + 1) : ℕ) : ℝ) = qR - jR - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc1, hc2] at hr1
    rw [hc3, hc4] at hr2
    have hCpos : 0 < (qR + jR + 1) * mR * (mR + jR + 2) * qR := by positivity
    have hL : (qR + jR + 1) * mR * (mR + jR + 2) * qR * binPoint N (m - (j + 1)) p =
        (mR - jR) * (mR + jR + 2) * qR ^ 2 * binPoint N (m - j) p := by
      have h1 : (qR + jR + 1) * mR * binPoint N (m - (j + 1)) p =
          (mR - jR) * qR * binPoint N (m - j) p := hr1.symm
      calc
        (qR + jR + 1) * mR * (mR + jR + 2) * qR * binPoint N (m - (j + 1)) p
          = ((mR + jR + 2) * qR) * ((qR + jR + 1) * mR * binPoint N (m - (j + 1)) p) := by ring
        _ = ((mR + jR + 2) * qR) * ((mR - jR) * qR * binPoint N (m - j) p) := by rw [h1]
        _ = (mR - jR) * (mR + jR + 2) * qR ^ 2 * binPoint N (m - j) p := by ring
    have hR : (qR + jR + 1) * mR * (mR + jR + 2) * qR * binPoint N (m + 1 + (j + 1)) p =
        (qR + jR + 1) * (qR - jR - 1) * mR ^ 2 * binPoint N (m + 1 + j) p := by
      have h2 : (mR + jR + 2) * qR * binPoint N (m + 1 + (j + 1)) p =
          (qR - jR - 1) * mR * binPoint N (m + 1 + j) p := hr2
      calc
        (qR + jR + 1) * mR * (mR + jR + 2) * qR * binPoint N (m + 1 + (j + 1)) p
          = ((qR + jR + 1) * mR) * ((mR + jR + 2) * qR * binPoint N (m + 1 + (j + 1)) p) := by ring
        _ = ((qR + jR + 1) * mR) * ((qR - jR - 1) * mR * binPoint N (m + 1 + j) p) := by rw [h2]
        _ = (qR + jR + 1) * (qR - jR - 1) * mR ^ 2 * binPoint N (m + 1 + j) p := by ring
    have hcoeff : (qR + jR + 1) * (qR - jR - 1) * mR ^ 2 ≤
        (mR - jR) * (mR + jR + 2) * qR ^ 2 := by
      have hdiff : (mR - jR) * (mR + jR + 2) * qR ^ 2 -
          (qR + jR + 1) * (qR - jR - 1) * mR ^ 2 =
          (2 * mR + 1) * qR ^ 2 + (jR + 1) ^ 2 * (mR ^ 2 - qR ^ 2) := by ring
      have hsq : 0 ≤ mR ^ 2 - qR ^ 2 := by nlinarith
      nlinarith
    have hnn1 : 0 ≤ binPoint N (m + 1 + j) p :=
      binPoint_nonneg (by positivity) (by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hmN.le)
    have hcoeff_nn : 0 ≤ (mR - jR) * (mR + jR + 2) * qR ^ 2 := by
      have hmj : 0 ≤ mR - jR := by
        rw [← hc1]; exact Nat.cast_nonneg _
      positivity
    have hineq : (qR + jR + 1) * (qR - jR - 1) * mR ^ 2 * binPoint N (m + 1 + j) p ≤
        (mR - jR) * (mR + jR + 2) * qR ^ 2 * binPoint N (m - j) p := by
      calc
        (qR + jR + 1) * (qR - jR - 1) * mR ^ 2 * binPoint N (m + 1 + j) p
          ≤ (mR - jR) * (mR + jR + 2) * qR ^ 2 * binPoint N (m + 1 + j) p :=
            mul_le_mul_of_nonneg_right hcoeff hnn1
        _ ≤ (mR - jR) * (mR + jR + 2) * qR ^ 2 * binPoint N (m - j) p :=
            mul_le_mul_of_nonneg_left hih hcoeff_nn
    rw [← hL, ← hR] at hineq
    exact le_of_mul_le_mul_left hineq hCpos

private lemma binSum_ge_half_of_ge (N m : ℕ) (h2m : N ≤ 2 * m) (hmN : m < N) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ range (m + 1), binPoint N k ((m : ℝ) / (N : ℝ)) := by
  set p : ℝ := (m : ℝ) / (N : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hmN.le
  have hsplit : ∑ k ∈ range (m + 1), binPoint N k p +
      ∑ j ∈ range (N - m), binPoint N (m + 1 + j) p = 1 := by
    have h1 := sum_binPoint_eq_one N p
    have hN : N + 1 = (m + 1) + (N - m) := by omega
    rw [hN, sum_range_add] at h1
    exact h1
  have hle : ∑ j ∈ range (N - m), binPoint N (m + 1 + j) p ≤
      ∑ k ∈ range (m + 1), binPoint N k p := by
    calc
      ∑ j ∈ range (N - m), binPoint N (m + 1 + j) p
        ≤ ∑ j ∈ range (N - m), binPoint N (m - j) p :=
          sum_le_sum fun j hj => binPoint_pair_ge N m h2m hmN j (mem_range.mp hj)
      _ = ∑ k ∈ (range (N - m)).image (fun j => m - j), binPoint N k p := by
          rw [sum_image]
          intro a ha b hb hab
          rw [mem_coe, mem_range] at ha hb
          dsimp only at hab
          omega
      _ ≤ ∑ k ∈ range (m + 1), binPoint N k p := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            rcases mem_image.mp hk with ⟨j, hj, rfl⟩
            rw [mem_range] at hj ⊢
            omega
          · intro k _ _
            exact binPoint_nonneg hp0 hp1
  linarith

private def binCDF (N m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), binPoint N k x

private lemma hasDerivAt_binCDF (N : ℕ) :
    ∀ m : ℕ, m < N → ∀ x : ℝ,
      HasDerivAt (binCDF N m)
        (-(((N - m : ℕ) : ℝ) * (N.choose m : ℝ) * x ^ m * (1 - x) ^ (N - m - 1))) x := by
  intro m
  induction m with
  | zero =>
    intro hN x
    have hfun : binCDF N 0 = fun t : ℝ => (1 - t) ^ N := by
      ext t; simp [binCDF, binPoint]
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 := h1.pow N
    convert h2 using 1
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    ring
  | succ m ih =>
    intro hmN x
    have hm_lt : m < N := by omega
    have hfun : binCDF N (m + 1) = fun t : ℝ =>
        binCDF N m t + (N.choose (m + 1) : ℝ) * (t ^ (m + 1) * (1 - t) ^ (N - (m + 1))) := by
      ext t
      simp [binCDF, sum_range_succ, binPoint]
    rw [hfun]
    have hd1 := ih hm_lt x
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd_pow1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x :=
      hasDerivAt_pow (m + 1) x
    have hd_pow2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (N - (m + 1)))
        (((N - (m + 1) : ℕ) : ℝ) * (1 - x) ^ (N - (m + 1) - 1) * (-1)) x :=
      hsub.pow (N - (m + 1))
    have hd_prod := (hd_pow1.mul hd_pow2).const_mul (N.choose (m + 1) : ℝ)
    have htot := hd1.add hd_prod
    convert htot using 1
    have hch := choose_mul_succ N m
    have hexp : N - m - 1 = N - (m + 1) := by omega
    rw [hexp]
    calc
      -(((N - (m + 1) : ℕ) : ℝ) * (N.choose (m + 1) : ℝ) * x ^ (m + 1) *
          (1 - x) ^ (N - (m + 1) - 1))
        = -((((N - m : ℕ) : ℝ) * (N.choose m : ℝ)) * x ^ m * (1 - x) ^ (N - (m + 1))) +
            (((m + 1 : ℕ) : ℝ) * (N.choose (m + 1) : ℝ)) * x ^ m * (1 - x) ^ (N - (m + 1)) -
            ((N - (m + 1) : ℕ) : ℝ) * (N.choose (m + 1) : ℝ) * x ^ (m + 1) *
              (1 - x) ^ (N - (m + 1) - 1) := by
          rw [← hch]; ring
      _ = -(((N - m : ℕ) : ℝ) * (N.choose m : ℝ) * x ^ m * (1 - x) ^ (N - (m + 1))) +
            (N.choose (m + 1) : ℝ) *
              (((m + 1 : ℕ) : ℝ) * x ^ m * (1 - x) ^ (N - (m + 1)) +
                x ^ (m + 1) * (((N - (m + 1) : ℕ) : ℝ) * (1 - x) ^ (N - (m + 1) - 1) * -1)) := by
          ring

private lemma binCDF_zero (N m : ℕ) : binCDF N m 0 = 1 := by
  unfold binCDF
  rw [sum_range_succ']
  simp [binPoint]

private lemma binCDF_one (N m : ℕ) (hmN : m < N) : binCDF N m 1 = 0 := by
  unfold binCDF
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  have hpos : N - k ≠ 0 := by omega
  simp [binPoint, zero_pow hpos]

private lemma beta_shift_le (N m : ℕ) (hm1 : 1 ≤ m) (h2m : 2 * m < N) :
    let p : ℝ := (m : ℝ) / (N : ℝ)
    ∀ u : ℝ, 0 ≤ u → u ≤ p →
      (p - u) ^ m * (1 - (p - u)) ^ (N - m - 1) ≤
        (p + u) ^ m * (1 - (p + u)) ^ (N - m - 1) := by
  intro p u hu0 hup
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos hmpos hNpos
  have hp_half : p < 1 / 2 := by
    change (m : ℝ) / (N : ℝ) < 1 / 2
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    have hcast : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast h2m
    linarith
  rcases hup.eq_or_lt with rfl | hult
  · rw [sub_self, zero_pow (by omega : m ≠ 0), zero_mul]
    have h2p1 : 0 ≤ 1 - (p + p) := by linarith
    positivity
  · let h : ℝ → ℝ := fun x =>
      (m : ℝ) * (Real.log (p + x) - Real.log (p - x)) +
        ((N - m - 1 : ℕ) : ℝ) * (Real.log (1 - p - x) - Real.log (1 - p + x))
    have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) p,
        HasDerivAt h
          ((m : ℝ) * ((p + x)⁻¹ + (p - x)⁻¹) -
            ((N - m - 1 : ℕ) : ℝ) * ((1 - p - x)⁻¹ + (1 - p + x)⁻¹)) x := by
      intro x hx
      have h1 : 0 < p + x := by linarith [hx.1]
      have h2 : 0 < p - x := by linarith [hx.2]
      have h3 : 0 < 1 - p - x := by linarith [hx.2, hp_half]
      have h4 : 0 < 1 - p + x := by linarith [hx.1, hp_half]
      have hd1 : HasDerivAt (fun t => Real.log (p + t)) ((p + x)⁻¹) x := by
        simpa using ((hasDerivAt_const x p).add (hasDerivAt_id x)).log h1.ne'
      have hd2 : HasDerivAt (fun t => Real.log (p - t)) (-(p - x)⁻¹) x := by
        have := ((hasDerivAt_const x p).sub (hasDerivAt_id x)).log h2.ne'
        simpa [neg_div, one_div] using this
      have hd3 : HasDerivAt (fun t => Real.log (1 - p - t)) (-(1 - p - x)⁻¹) x := by
        have := ((hasDerivAt_const x (1 - p)).sub (hasDerivAt_id x)).log h3.ne'
        simpa [neg_div, one_div] using this
      have hd4 : HasDerivAt (fun t => Real.log (1 - p + t)) ((1 - p + x)⁻¹) x := by
        simpa using ((hasDerivAt_const x (1 - p)).add (hasDerivAt_id x)).log h4.ne'
      have htot := ((hd1.sub hd2).const_mul (m : ℝ)).add
        ((hd3.sub hd4).const_mul ((N - m - 1 : ℕ) : ℝ))
      convert htot using 1
      ring
    have hd_nonneg : ∀ x ∈ Set.Ico (0 : ℝ) p,
        0 ≤ (m : ℝ) * ((p + x)⁻¹ + (p - x)⁻¹) -
          ((N - m - 1 : ℕ) : ℝ) * ((1 - p - x)⁻¹ + (1 - p + x)⁻¹) := by
      intro x hx
      have h1 : 0 < p + x := by linarith [hx.1]
      have h2 : 0 < p - x := by linarith [hx.2]
      have h3 : 0 < 1 - p - x := by linarith [hx.2, hp_half]
      have h4 : 0 < 1 - p + x := by linarith [hx.1, hp_half]
      have hm_eq : (m : ℝ) = (N : ℝ) * p := by
        change (m : ℝ) = (N : ℝ) * ((m : ℝ) / (N : ℝ))
        field_simp [hNpos.ne']
      have hnm_le : ((N - m - 1 : ℕ) : ℝ) ≤ (N : ℝ) * (1 - p) := by
        have hcast : ((N - m - 1 : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
        linarith
      have hpos_sum : 0 < (1 - p - x)⁻¹ + (1 - p + x)⁻¹ := by positivity
      have hstep : ((N - m - 1 : ℕ) : ℝ) * ((1 - p - x)⁻¹ + (1 - p + x)⁻¹) ≤
          (N : ℝ) * (1 - p) * ((1 - p - x)⁻¹ + (1 - p + x)⁻¹) :=
        mul_le_mul_of_nonneg_right hnm_le hpos_sum.le
      have hmain : (N : ℝ) * (1 - p) * ((1 - p - x)⁻¹ + (1 - p + x)⁻¹) ≤
          (N : ℝ) * p * ((p + x)⁻¹ + (p - x)⁻¹) := by
        have hden1 : 0 < (p + x) * (p - x) := mul_pos h1 h2
        have hden2 : 0 < (1 - p - x) * (1 - p + x) := mul_pos h3 h4
        have hdiff : (N : ℝ) * p * ((p + x)⁻¹ + (p - x)⁻¹) -
            (N : ℝ) * (1 - p) * ((1 - p - x)⁻¹ + (1 - p + x)⁻¹) =
            2 * (N : ℝ) * x ^ 2 * ((1 - p) ^ 2 - p ^ 2) /
              (((p + x) * (p - x)) * ((1 - p - x) * (1 - p + x))) := by
          field_simp [h1.ne', h2.ne', h3.ne', h4.ne']
          ring
        have hnum : 0 ≤ 2 * (N : ℝ) * x ^ 2 * ((1 - p) ^ 2 - p ^ 2) := by
          have h1mp : 0 < (1 - p) ^ 2 - p ^ 2 := by nlinarith
          positivity
        have hdiv : 0 ≤ 2 * (N : ℝ) * x ^ 2 * ((1 - p) ^ 2 - p ^ 2) /
            (((p + x) * (p - x)) * ((1 - p - x) * (1 - p + x))) :=
          div_nonneg hnum (mul_pos hden1 hden2).le
        linarith
      rw [hm_eq]
      linarith
    have hmono : MonotoneOn h (Set.Icc (0 : ℝ) u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · intro x hx
        exact (hderiv x ⟨hx.1, lt_of_le_of_lt hx.2 hult⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1.le, lt_trans hx.2 hult⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hx.1.le, lt_trans hx.2 hult⟩).deriv]
        exact hd_nonneg x ⟨hx.1.le, lt_trans hx.2 hult⟩
    have hh0 : h 0 = 0 := by simp [h]
    have hhu : 0 ≤ h u := by
      rw [← hh0]
      exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have h1 : 0 < p + u := by linarith
    have h2 : 0 < p - u := by linarith
    have h3 : 0 < 1 - p - u := by linarith
    have h4 : 0 < 1 - p + u := by linarith
    have hexp_ge : 1 ≤ Real.exp (h u) := Real.one_le_exp hhu
    have hexp_eq : Real.exp (h u) =
        ((p + u) ^ m * (1 - (p + u)) ^ (N - m - 1)) /
          ((p - u) ^ m * (1 - (p - u)) ^ (N - m - 1)) := by
      unfold h
      rw [Real.exp_add, mul_sub, mul_sub, Real.exp_sub, Real.exp_sub]
      rw [mul_comm (m : ℝ) (Real.log (p + u)), mul_comm (m : ℝ) (Real.log (p - u)),
        mul_comm ((N - m - 1 : ℕ) : ℝ) (Real.log (1 - p - u)),
        mul_comm ((N - m - 1 : ℕ) : ℝ) (Real.log (1 - p + u))]
      rw [← Real.rpow_def_of_pos h1, ← Real.rpow_def_of_pos h2,
        ← Real.rpow_def_of_pos h3, ← Real.rpow_def_of_pos h4]
      rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
      have hs1 : 1 - (p + u) = 1 - p - u := by ring
      have hs2 : 1 - (p - u) = 1 - p + u := by ring
      rw [hs1, hs2]
      field_simp [(pow_pos h2 m).ne', (pow_pos h4 (N - m - 1)).ne']
    rw [hexp_eq, one_le_div (mul_pos (pow_pos h2 m) (pow_pos (show 0 < 1 - (p - u) by linarith) _))]
      at hexp_ge
    exact hexp_ge

private lemma binSum_ge_half_of_lt (N m : ℕ) (hm1 : 1 ≤ m) (h2m : 2 * m < N) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ range (m + 1), binPoint N k ((m : ℝ) / (N : ℝ)) := by
  set p : ℝ := (m : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (by omega)) hNpos
  have hp_half : p < 1 / 2 := by
    change (m : ℝ) / (N : ℝ) < 1 / 2
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    have hcast : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast h2m
    linarith
  have hmN : m < N := by omega
  let c : ℝ := ((N - m : ℕ) : ℝ) * (N.choose m : ℝ)
  have hc_pos : 0 < c := by
    have hch : 0 < N.choose m := Nat.choose_pos hmN.le
    have hnm : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let g : ℝ → ℝ := fun t => t ^ m * (1 - t) ^ (N - m - 1)
  have hg_cont : Continuous g := by fun_prop
  have hftc1 : ∫ t in p..1, (-c * g t) = binCDF N m 1 - binCDF N m p := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      convert hasDerivAt_binCDF N m hmN x using 1
      dsimp only [c, g]; ring
    · exact (continuous_const.mul hg_cont).intervalIntegrable p 1
  have hftc0 : ∫ t in (0 : ℝ)..p, (-c * g t) = binCDF N m p - binCDF N m 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      convert hasDerivAt_binCDF N m hmN x using 1
      dsimp only [c, g]; ring
    · exact (continuous_const.mul hg_cont).intervalIntegrable 0 p
  rw [intervalIntegral.integral_const_mul, binCDF_one N m hmN, zero_sub] at hftc1
  rw [intervalIntegral.integral_const_mul, binCDF_zero N m] at hftc0
  have hL : binCDF N m p = c * ∫ t in p..1, g t := by linarith
  have hR : 1 - binCDF N m p = c * ∫ t in (0 : ℝ)..p, g t := by linarith
  have hint_le : ∫ t in (0 : ℝ)..p, g t ≤ ∫ t in p..1, g t := by
    have hsub : ∫ t in (0 : ℝ)..p, g t = ∫ u in (0 : ℝ)..p, g (p - u) := by
      rw [intervalIntegral.integral_comp_sub_left g p (a := (0 : ℝ)) (b := p)]
      simp
    have hadd : ∫ u in (0 : ℝ)..p, g (p + u) = ∫ t in p..(p + p), g t := by
      rw [intervalIntegral.integral_comp_add_left g p (a := (0 : ℝ)) (b := p)]
      simp
    have hmono : ∫ u in (0 : ℝ)..p, g (p - u) ≤ ∫ u in (0 : ℝ)..p, g (p + u) := by
      apply intervalIntegral.integral_mono_on hp_pos.le
      · exact (hg_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 p
      · exact (hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 p
      · intro u hu
        exact beta_shift_le N m hm1 h2m u hu.1 hu.2
    have htail : 0 ≤ ∫ t in (p + p)..1, g t := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      dsimp only [g]
      exact mul_nonneg (pow_nonneg (by linarith [ht.1]) _) (pow_nonneg (by linarith [ht.2]) _)
    have hsplit_int : (∫ t in p..(p + p), g t) + ∫ t in (p + p)..1, g t = ∫ t in p..1, g t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) p (p + p))
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (p + p) 1)
    linarith
  have hcm : 1 - binCDF N m p ≤ binCDF N m p := by
    rw [hR, hL]
    exact mul_le_mul_of_nonneg_left hint_le hc_pos.le
  change (1 / 2 : ℝ) ≤ binCDF N m p
  linarith

private lemma binSum_ge_half (N m : ℕ) (hN : 0 < N) (hmN : m ≤ N) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ range (m + 1), binPoint N k ((m : ℝ) / (N : ℝ)) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [binPoint]
    norm_num
  · by_cases hmeq : m = N
    · subst hmeq
      rw [sum_binPoint_eq_one]
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have hmlt : m < N := by omega
      by_cases h2m : N ≤ 2 * m
      · exact binSum_ge_half_of_ge N m h2m hmlt
      · exact binSum_ge_half_of_lt N m hm1 (by omega)

private lemma recovered_mono {a b : ℕ} {S₁ S₂ : Edges a b} {M : RMat a b}
    (hsub : S₁ ⊆ S₂) (hrec : recovered S₁ M) : recovered S₂ M := by
  intro Y hag hnuc
  exact hrec Y (fun i j hij => hag i j (hsub hij)) hnuc

private lemma subsetPr_antitone_step (a b k : ℕ) (P : Edges a b → Prop)
    (hanti : ∀ S₁ S₂ : Edges a b, S₁ ⊆ S₂ → P S₂ → P S₁)
    (hk : k < a * b) :
    subsetPr a b (k + 1) P ≤ subsetPr a b k P := by
  classical
  let s : Finset (Edges a b) := (univ.powersetCard k).filter P
  let t : Finset (Edges a b) := (univ.powersetCard (k + 1)).filter P
  have hcardU : (univ : Finset (Fin a × Fin b)).card = a * b := by
    simp [Fintype.card_prod]
  have hcount :
      ∑ S ∈ s, ((t.filter (fun T => S ⊆ T)).card) =
        ∑ T ∈ t, ((s.filter (fun S => S ⊆ T)).card) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hbelow : ∀ T ∈ t, (s.filter (fun S => S ⊆ T)).card = k + 1 := by
    intro T hT
    have hT' := mem_filter.mp hT
    have hTcard : T.card = k + 1 := (mem_powersetCard.mp hT'.1).2
    have heq : s.filter (fun S => S ⊆ T) = T.powersetCard k := by
      ext S
      simp only [mem_filter, mem_powersetCard, s]
      constructor
      · rintro ⟨⟨⟨_, hScard⟩, _⟩, hST⟩
        exact ⟨hST, hScard⟩
      · rintro ⟨hST, hScard⟩
        exact ⟨⟨⟨subset_univ S, hScard⟩, hanti S T hST hT'.2⟩, hST⟩
    rw [heq, card_powersetCard, hTcard, Nat.choose_succ_self_right]
  have habove : ∀ S ∈ s, (t.filter (fun T => S ⊆ T)).card ≤ a * b - k := by
    intro S hS
    have hScard : S.card = k := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hsub : t.filter (fun T => S ⊆ T) ⊆ (univ \ S).image (fun e => insert e S) := by
      intro T hT
      have hT1 := mem_filter.mp hT
      have hTcard : T.card = k + 1 := (mem_powersetCard.mp (mem_filter.mp hT1.1).1).2
      have hST : S ⊆ T := hT1.2
      have hne : (T \ S).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hST, hTcard, hScard]
        omega
      obtain ⟨e, he⟩ := hne
      have heT : e ∈ T := (mem_sdiff.mp he).1
      have heS : e ∉ S := (mem_sdiff.mp he).2
      refine mem_image.mpr ⟨e, mem_sdiff.mpr ⟨mem_univ e, heS⟩, ?_⟩
      apply eq_of_subset_of_card_le
      · exact insert_subset heT hST
      · rw [card_insert_of_notMem heS, hScard, hTcard]
    calc
      (t.filter (fun T => S ⊆ T)).card
        ≤ ((univ \ S).image (fun e => insert e S)).card := card_le_card hsub
      _ ≤ (univ \ S).card := card_image_le
      _ = a * b - k := by rw [card_sdiff_of_subset (subset_univ S), hcardU, hScard]
  have h1 : t.card * (k + 1) ≤ s.card * (a * b - k) := by
    calc
      t.card * (k + 1)
        = ∑ T ∈ t, (s.filter (fun S => S ⊆ T)).card := by
          rw [sum_congr rfl hbelow, sum_const, smul_eq_mul]
      _ = ∑ S ∈ s, (t.filter (fun T => S ⊆ T)).card := hcount.symm
      _ ≤ ∑ _S ∈ s, (a * b - k) := sum_le_sum habove
      _ = s.card * (a * b - k) := by rw [sum_const, smul_eq_mul]
  have h1R : (t.card : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (s.card : ℝ) * ((a * b - k : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hch := choose_mul_succ (a * b) k
  have hpos1 : (0 : ℝ) < ((a * b).choose (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos2 : (0 : ℝ) < ((a * b).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  unfold subsetPr
  change (t.card : ℝ) / ((a * b).choose (k + 1) : ℝ) ≤ (s.card : ℝ) / ((a * b).choose k : ℝ)
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hmul : (t.card : ℝ) * ((a * b).choose k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
      (s.card : ℝ) * ((a * b).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    calc
      (t.card : ℝ) * ((a * b).choose k : ℝ) * ((k + 1 : ℕ) : ℝ)
        = ((t.card : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((a * b).choose k : ℝ) := by ring
      _ ≤ ((s.card : ℝ) * ((a * b - k : ℕ) : ℝ)) * ((a * b).choose k : ℝ) :=
          mul_le_mul_of_nonneg_right h1R hpos2.le
      _ = (s.card : ℝ) * (((a * b - k : ℕ) : ℝ) * ((a * b).choose k : ℝ)) := by ring
      _ = (s.card : ℝ) * (((k + 1 : ℕ) : ℝ) * ((a * b).choose (k + 1) : ℝ)) := by rw [hch]
      _ = (s.card : ℝ) * ((a * b).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hkpos

private lemma subsetPr_antitone (a b : ℕ) (P : Edges a b → Prop)
    (hanti : ∀ S₁ S₂ : Edges a b, S₁ ⊆ S₂ → P S₂ → P S₁) :
    ∀ k m : ℕ, k ≤ m → m ≤ a * b → subsetPr a b m P ≤ subsetPr a b k P := by
  intro k m hkm
  induction m with
  | zero =>
    intro _
    have hk0 : k = 0 := by omega
    subst hk0
    exact le_rfl
  | succ m ih =>
    intro hm
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · exact (subsetPr_antitone_step a b m P hanti (by omega)).trans
        (ih (by omega) (by omega))

private def ofEdges {a b : ℕ} (E : Edges a b) : Rows a b :=
  fun i => univ.filter fun j => (i, j) ∈ E

private def rowsEdgesEquiv (a b : ℕ) : Rows a b ≃ Edges a b where
  toFun := asEdges
  invFun := ofEdges
  left_inv S := by
    ext i j
    simp [ofEdges, asEdges]
  right_inv E := by
    ext ⟨i, j⟩
    simp [ofEdges, asEdges]

private lemma card_asEdges {a b : ℕ} (S : Rows a b) :
    (asEdges S).card = ∑ i : Fin a, (S i).card := by
  classical
  have h1 : asEdges S = univ.biUnion (fun i : Fin a => (S i).image (fun j => (i, j))) := by
    ext ⟨i, j⟩
    simp [asEdges]
  rw [h1, card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_of_injective _ fun x y hxy => (Prod.mk.inj hxy).2
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨x, _, rfl⟩
    rcases mem_image.mp hp2 with ⟨y, _, hy⟩
    exact hij (Prod.mk.inj hy).1.symm

private lemma gridMass_eq_edgeMass {a b : ℕ} (p : ℝ) (S : Rows a b) :
    gridMass p S = p ^ (asEdges S).card * (1 - p) ^ (a * b - (asEdges S).card) := by
  unfold gridMass rowMass
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, card_asEdges]
  congr 2
  have hle : ∀ i ∈ (univ : Finset (Fin a)), (S i).card ≤ b := fun i _ =>
    (card_le_univ (S i)).trans_eq (Fintype.card_fin b)
  have hsum : ∑ i : Fin a, (b - (S i).card) + ∑ i : Fin a, (S i).card = a * b := by
    rw [← sum_add_distrib]
    calc
      ∑ i : Fin a, (b - (S i).card + (S i).card)
        = ∑ _i : Fin a, b := sum_congr rfl fun i hi => Nat.sub_add_cancel (hle i hi)
      _ = a * b := by simp
  omega

private lemma gridPr_eq_sum_subsetPr (a b : ℕ) (p : ℝ) (P : Edges a b → Prop) :
    gridPr p (fun S : Rows a b => P (asEdges S)) =
      ∑ k ∈ range (a * b + 1), binPoint (a * b) k p * subsetPr a b k P := by
  classical
  unfold gridPr gridMean
  have hbij :
      ∑ S : Rows a b, gridMass p S * (if P (asEdges S) then (1 : ℝ) else 0) =
        ∑ E : Edges a b,
          (p ^ E.card * (1 - p) ^ (a * b - E.card)) * (if P E then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (rowsEdgesEquiv a b) _ _ fun S => ?_
    change gridMass p S * (if P (asEdges S) then 1 else 0) =
      (p ^ (asEdges S).card * (1 - p) ^ (a * b - (asEdges S).card)) *
        (if P (asEdges S) then 1 else 0)
    rw [gridMass_eq_edgeMass]
  rw [hbij]
  have hpart :
      ∑ E : Edges a b,
          (p ^ E.card * (1 - p) ^ (a * b - E.card)) * (if P E then (1 : ℝ) else 0) =
        ∑ k ∈ range (a * b + 1),
          ∑ E ∈ univ.powersetCard k,
            (p ^ E.card * (1 - p) ^ (a * b - E.card)) * (if P E then (1 : ℝ) else 0) := by
    have huniv : (univ : Finset (Edges a b)) =
        (range (a * b + 1)).biUnion (fun k => (univ : Finset (Fin a × Fin b)).powersetCard k) := by
      ext E
      simp only [mem_univ, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and,
        true_iff]
      refine ⟨E.card, ?_, rfl⟩
      have hc : E.card ≤ a * b :=
        (card_le_univ E).trans_eq (by simp [Fintype.card_prod])
      omega
    conv_lhs => rw [huniv]
    rw [sum_biUnion]
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro E hE1 hE2
    exact hne ((mem_powersetCard.mp hE1).2.symm.trans (mem_powersetCard.mp hE2).2)
  rw [hpart]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have hk_le : k ≤ a * b := by omega
  have hch_pos : ((a * b).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
  have hinner :
      ∑ E ∈ (univ : Finset (Fin a × Fin b)).powersetCard k,
          (p ^ E.card * (1 - p) ^ (a * b - E.card)) * (if P E then (1 : ℝ) else 0) =
        (p ^ k * (1 - p) ^ (a * b - k)) * (((univ.powersetCard k).filter P).card : ℝ) := by
    calc
      ∑ E ∈ (univ : Finset (Fin a × Fin b)).powersetCard k,
          (p ^ E.card * (1 - p) ^ (a * b - E.card)) * (if P E then (1 : ℝ) else 0)
        = ∑ E ∈ (univ : Finset (Fin a × Fin b)).powersetCard k,
            if P E then p ^ k * (1 - p) ^ (a * b - k) else 0 := by
          apply sum_congr rfl
          intro E hE
          rw [(mem_powersetCard.mp hE).2]
          split_ifs <;> ring
      _ = ∑ _E ∈ ((univ : Finset (Fin a × Fin b)).powersetCard k).filter P,
            (p ^ k * (1 - p) ^ (a * b - k)) := by
          rw [sum_filter]
      _ = (p ^ k * (1 - p) ^ (a * b - k)) * (((univ.powersetCard k).filter P).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [hinner]
  unfold binPoint subsetPr
  field_simp [hch_pos]

-- [REPAIR] IMPLICIT_GUARD: The frozen statement Audit.A10219.claim_62 makes explicit the paper's standing domain assumptions 0 < a and 0 < b (matrix dimensions n_1, n_2 >= 1 in L1415-L1420 so p = m/(a*b) has positive denominator) and m <= a*b (subset size of an a*b grid in L1412-L1420 so choose (a*b) m > 0 and p <= 1).
theorem solution : Audit.A10219.claim_62 := by
  intro a b m M ha hb hm
  let P : Edges a b → Prop := fun S => ¬ recovered S M
  have hanti : ∀ S₁ S₂ : Edges a b, S₁ ⊆ S₂ → P S₂ → P S₁ := fun S₁ S₂ hsub h2 h1 =>
    h2 (recovered_mono hsub h1)
  have hNpos : 0 < a * b := Nat.mul_pos ha hb
  have hp_eq : gridRate a b m = (m : ℝ) / ((a * b : ℕ) : ℝ) := by
    unfold gridRate
    rw [Nat.cast_mul]
  have hp0 : 0 ≤ gridRate a b m := by
    rw [hp_eq]; positivity
  have hp1 : gridRate a b m ≤ 1 := by
    rw [hp_eq, div_le_one (Nat.cast_pos.mpr hNpos)]
    exact_mod_cast hm
  have hsub_nn : ∀ k : ℕ, 0 ≤ subsetPr a b k P := fun k => by
    unfold subsetPr
    positivity
  have hgrid :
      (∑ k ∈ range (m + 1), binPoint (a * b) k (gridRate a b m)) * subsetPr a b m P ≤
        gridPr (gridRate a b m) (fun S => P (asEdges S)) := by
    rw [gridPr_eq_sum_subsetPr a b (gridRate a b m) P, sum_mul]
    calc
      ∑ k ∈ range (m + 1), binPoint (a * b) k (gridRate a b m) * subsetPr a b m P
        ≤ ∑ k ∈ range (m + 1), binPoint (a * b) k (gridRate a b m) * subsetPr a b k P := by
          apply sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left
            (subsetPr_antitone a b P hanti k m (Nat.lt_succ_iff.mp (mem_range.mp hk)) hm)
            (binPoint_nonneg hp0 hp1)
      _ ≤ ∑ k ∈ range (a * b + 1), binPoint (a * b) k (gridRate a b m) * subsetPr a b k P := by
          apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm))
          intro k _ _
          exact mul_nonneg (binPoint_nonneg hp0 hp1) (hsub_nn k)
  have hmed : (1 / 2 : ℝ) ≤ ∑ k ∈ range (m + 1), binPoint (a * b) k (gridRate a b m) := by
    rw [hp_eq]
    exact binSum_ge_half (a * b) m hNpos hm
  have hmul : (1 / 2 : ℝ) * subsetPr a b m P ≤
      gridPr (gridRate a b m) (fun S => P (asEdges S)) :=
    (mul_le_mul_of_nonneg_right hmed (hsub_nn m)).trans hgrid
  linarith

end Sub.S11522
