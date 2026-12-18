import Mathlib
import Audit.A3895

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7414

open Audit.A3895
open Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator ENNReal Nat Topology

lemma pow_apply_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∀ (k : ℕ) (i j : Fin d), 0 ≤ (M ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero]
    by_cases h : i = j
    · simp [Matrix.one_apply, h]
    · simp [Matrix.one_apply, h]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

lemma tendsto_pow_zero_of_spectralRadius_lt_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : spectralRadius ℂ A < 1) : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0) := by
  have hgr : gelfandRadius A < 1 := by
    have h1 := spectrum.spectralRadius_eq_gelfandRadius A
    rw [h1, ENNReal.ofReal_lt_one] at hA
    exact hA
  set r : ℝ := (gelfandRadius A + 1) / 2 with hr
  have hgrr : gelfandRadius A < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg A).trans hgrr.le
  have hev : ∀ᶠ n : ℕ in atTop, ‖A ^ n‖ ^ (n : ℝ)⁻¹ < r :=
    (tendsto_gelfandRadius A).eventually (isOpen_Iio.mem_nhds hgrr)
  have hbound : ∀ᶠ n : ℕ in atTop, ‖A ^ n‖ ≤ r ^ n := by
    filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn0 : n ≠ 0 := by omega
    have hx : 0 ≤ ‖A ^ n‖ := norm_nonneg _
    have hmain : (‖A ^ n‖ ^ (n : ℝ)⁻¹) ^ n = ‖A ^ n‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀, Real.rpow_one]
      exact_mod_cast hn0
    rw [← hmain]
    exact (pow_lt_pow_left₀ hn (Real.rpow_nonneg hx _) hn0).le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
lemma matrix_map_pow {d : ℕ} {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β)
    {M : Matrix (Fin d) (Fin d) α} (n : ℕ) : (M.map f) ^ n = (M ^ n).map f := by
  induction n with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Matrix.map_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

lemma nilpotent_of_binary_of_spectralRadius_lt_one {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : ntearsBinary B) (hρ : spectralRadius ℂ (B.map (algebraMap ℝ ℂ)) < 1) :
    ∃ n, B ^ n = 0 := by
  let N : Matrix (Fin d) (Fin d) ℕ := fun i j => if B i j = 1 then 1 else 0
  have hBN : ∀ i j, B i j = (N i j : ℝ) := by
    intro i j
    rcases hB i j with h | h
    · simp [N, h]
    · simp [N, h]
  have hBmap : B = N.map (Nat.castRingHom ℝ) := by
    ext i j
    exact hBN i j
  have hBcmap : B.map (algebraMap ℝ ℂ) = N.map (Nat.castRingHom ℂ) := by
    rw [hBmap, Matrix.map_map]
    have hcomp : ⇑(algebraMap ℝ ℂ) ∘ ⇑(Nat.castRingHom ℝ) = ⇑(Nat.castRingHom ℂ) := by
      funext m
      simp
    rw [hcomp]
  have htend : Tendsto (fun n : ℕ => (N ^ n).map (Nat.castRingHom ℂ)) atTop (𝓝 0) := by
    have h := tendsto_pow_zero_of_spectralRadius_lt_one hρ
    simpa only [hBcmap, matrix_map_pow] using h
  have hentry : ∀ i j, ∀ᶠ n : ℕ in atTop, (N ^ n) i j = 0 := by
    intro i j
    have h1 : Tendsto (fun n : ℕ => ((N ^ n).map (Nat.castRingHom ℂ)) i) atTop
        (𝓝 ((0 : Matrix (Fin d) (Fin d) ℂ) i)) :=
      (continuous_apply i).tendsto 0 |>.comp htend
    have h2 : Tendsto (fun n : ℕ => ((N ^ n).map (Nat.castRingHom ℂ)) i j) atTop
        (𝓝 ((0 : Matrix (Fin d) (Fin d) ℂ) i j)) :=
      (continuous_apply j).tendsto _ |>.comp h1
    simp only [Matrix.zero_apply] at h2
    have h3 : Tendsto (fun n : ℕ => ((N ^ n) i j : ℝ)) atTop (𝓝 0) := by
      have h4 := h2.norm
      simpa using h4
    have h5 : ∀ᶠ n : ℕ in atTop, ((N ^ n) i j : ℝ) < 1 :=
      h3.eventually (isOpen_Iio.mem_nhds zero_lt_one)
    filter_upwards [h5] with n hn
    exact Nat.cast_lt_one.mp hn
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i j, (N ^ n) i j = 0 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    exact hentry i j
  obtain ⟨K, hK⟩ := eventually_atTop.mp hall
  refine ⟨K, ?_⟩
  ext i j
  rw [hBmap, matrix_map_pow, Matrix.map_apply, hK K le_rfl i j]
  simp
theorem solution : Audit.A3895.claim_2 := by
  intro d B hB hρ
  have hnonneg : ∀ i j, 0 ≤ B i j := by
    intro i j
    rcases hB i j with h | h <;> simp [h]
  obtain ⟨K, hK⟩ := nilpotent_of_binary_of_spectralRadius_lt_one hB hρ
  have hm : B ^ (K + 1) = 0 := by rw [pow_succ, hK, zero_mul]
  have hgeom : ((1 : Matrix (Fin d) (Fin d) ℝ) - B) * (∑ k ∈ Finset.range (K + 1), B ^ k) = 1 := by
    have h1 := mul_geom_sum B (K + 1)
    rw [hm] at h1
    have h2 : (1 : Matrix (Fin d) (Fin d) ℝ) - B = -(B - 1) := by abel
    rw [h2, neg_mul, h1]
    norm_num
  have hinv : ((1 : Matrix (Fin d) (Fin d) ℝ) - B)⁻¹ = ∑ k ∈ Finset.range (K + 1), B ^ k :=
    Matrix.inv_eq_right_inv hgeom
  have hsplit : ∑ k ∈ Finset.range (K + 1), Matrix.trace (B ^ k) =
      (d : ℝ) + ∑ k ∈ Finset.range K, Matrix.trace (B ^ (k + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Matrix.trace_one, Fintype.card_fin]
    ring
  have htr_inv : Matrix.trace (((1 : Matrix (Fin d) (Fin d) ℝ) - B)⁻¹) =
      (d : ℝ) + ∑ k ∈ Finset.range K, Matrix.trace (B ^ (k + 1)) := by
    rw [hinv, Matrix.trace_sum, hsplit]
  constructor
  · intro hDAG
    have hzero : ∀ k, 1 ≤ k → Matrix.trace (B ^ k) = 0 := by
      intro k hk
      rw [Matrix.trace]
      exact Finset.sum_eq_zero fun i _ => hDAG k hk i
    rw [htr_inv]
    have hzero' : ∀ k ∈ Finset.range K, Matrix.trace (B ^ (k + 1)) = 0 :=
      fun k _ => hzero (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    rw [Finset.sum_eq_zero hzero', add_zero]
  · intro htr
    have hsum0 : ∑ k ∈ Finset.range K, Matrix.trace (B ^ (k + 1)) = 0 := by
      rw [htr_inv] at htr
      linarith
    have htrace_nonneg : ∀ k, 0 ≤ Matrix.trace (B ^ k) := by
      intro k
      rw [Matrix.trace]
      exact Finset.sum_nonneg fun i _ => pow_apply_nonneg hnonneg k i i
    have hzero : ∀ k ∈ Finset.range K, Matrix.trace (B ^ (k + 1)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => htrace_nonneg (k + 1)).mp hsum0
    intro k hk i
    by_cases hkm : k < K + 1
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hk' : k' ∈ Finset.range K := by simp only [Finset.mem_range]; omega
      have h1 : Matrix.trace (B ^ (k' + 1)) = 0 := hzero k' hk'
      have hsum : ∑ i, (B ^ (k' + 1)) i i = 0 := by
        simpa [Matrix.trace] using h1
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => pow_apply_nonneg hnonneg (k' + 1) i i)).mp hsum i (Finset.mem_univ i)
    · have hk1 : K + 1 ≤ k := by omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
      have hpow : B ^ (K + 1 + t) = 0 := by rw [pow_add, hm, zero_mul]
      rw [hpow]
      simp

end Sub.S7414
