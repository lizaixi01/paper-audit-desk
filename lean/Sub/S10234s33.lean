import Mathlib
import Audit.A10234
import Audit.A10234s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s33

private lemma mean2_eq {n : ℕ} (a : Audit.A10234.Tab n) :
    Audit.A10234.mean2 a = (∑ i : Fin n, ∑ j : Fin n, a i j) / (n : ℝ) ^ 2 := by
  unfold Audit.A10234.mean2 Audit.A10234.avg
  rw [← Finset.sum_div, div_div, sq]

private lemma emp_distTab_eq {n : ℕ} (x y : Fin n → ℝ) :
    Audit.A10234.emp (Audit.A10234.distTab x) (Audit.A10234.distTab y) =
      Audit.A10234s33.empiricalDistanceCovarianceSq x y := by
  unfold Audit.A10234.emp Audit.A10234.rawProd Audit.A10234.dc
    Audit.A10234s33.empiricalDistanceCovarianceSq Audit.A10234s33.sampleDoubleCenter
    Audit.A10234s33.sampleRowMean Audit.A10234s33.sampleColumnMean
    Audit.A10234s33.sampleGrandMean Audit.A10234s33.sampleDistance Audit.A10234.distTab
  simp only [mean2_eq, Audit.A10234.avg, Real.dist_eq]

private lemma sampleR_eq {n : ℕ} (x y : Fin n → ℝ) :
    Audit.A10234.sampleR (Audit.A10234.distTab x) (Audit.A10234.distTab y) =
      Audit.A10234s33.empiricalDistanceCorrelation x y := by
  unfold Audit.A10234.sampleR Audit.A10234.scaled
    Audit.A10234s33.empiricalDistanceCorrelation Audit.A10234s33.empiricalDistanceCorrelationSq
  simp only [emp_distTab_eq, gt_iff_lt]

private lemma covN_eq {n : ℕ} (x y : Fin n → ℝ) :
    Audit.A10234.covN x y = Audit.A10234s33.sampleCovarianceSum x y / (n : ℝ) := rfl

private lemma covN_self_eq {n : ℕ} (x : Fin n → ℝ) :
    Audit.A10234.covN x x = Audit.A10234s33.sampleVarianceSum x / (n : ℝ) := by
  unfold Audit.A10234.covN Audit.A10234.avg Audit.A10234s33.sampleVarianceSum
    Audit.A10234s33.sampleMean
  congr 1; apply Finset.sum_congr rfl; intro i _; ring

private lemma covN_self_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ Audit.A10234.covN x x := by
  unfold Audit.A10234.covN Audit.A10234.avg
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg n)
  exact mul_self_nonneg _

private lemma pearN_eq {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ)
    (hpos : 0 < Audit.A10234.covN x x * Audit.A10234.covN y y) :
    Audit.A10234.pearN x y = Audit.A10234s33.sampleProductMomentCorrelation x y := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar_pos : 0 < Audit.A10234s33.sampleVarianceSum x * Audit.A10234s33.sampleVarianceSum y := by
    rw [covN_self_eq, covN_self_eq, div_mul_div_comm, ← sq] at hpos
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hnR)).mp hpos
  unfold Audit.A10234.pearN Audit.A10234s33.sampleProductMomentCorrelation
  rw [ite_eq_left hvar_pos, covN_eq, covN_self_eq, covN_self_eq, div_mul_div_comm, ← sq,
    Real.sqrt_div (le_of_lt hvar_pos), Real.sqrt_sq (le_of_lt hnR)]
  field_simp [ne_of_gt hnR]

private lemma sampleR_zero_of_covN_zero {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ)
    (hzero : Audit.A10234.covN x x = 0) :
    Audit.A10234.sampleR (Audit.A10234.distTab x) (Audit.A10234.distTab y) = 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, (x i - Audit.A10234.avg x) ^ 2 = 0 := by
    have h1 : (∑ i : Fin n, (x i - Audit.A10234.avg x) * (x i - Audit.A10234.avg x)) = 0 := by
      unfold Audit.A10234.covN Audit.A10234.avg at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hnR)
    simpa [sq] using h1
  have hconst : ∀ i : Fin n, x i = Audit.A10234.avg x := by
    intro i
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hsq]
  have hdt : ∀ i j : Fin n, Audit.A10234.distTab x i j = 0 := by
    intro i j
    simp [Audit.A10234.distTab, hconst i, hconst j]
  have hdc : ∀ i j : Fin n, Audit.A10234.dc (Audit.A10234.distTab x) i j = 0 := by
    intro i j
    simp [Audit.A10234.dc, Audit.A10234.mean2, Audit.A10234.avg, hdt]
  have hemp : Audit.A10234.emp (Audit.A10234.distTab x) (Audit.A10234.distTab x) = 0 := by
    simp [Audit.A10234.emp, Audit.A10234.rawProd, Audit.A10234.mean2, Audit.A10234.avg, hdc]
  simp [Audit.A10234.sampleR, Audit.A10234.scaled, hemp]

private lemma sampleR_zero_of_covN_zero_right {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ)
    (hzero : Audit.A10234.covN y y = 0) :
    Audit.A10234.sampleR (Audit.A10234.distTab x) (Audit.A10234.distTab y) = 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, (y i - Audit.A10234.avg y) ^ 2 = 0 := by
    have h1 : (∑ i : Fin n, (y i - Audit.A10234.avg y) * (y i - Audit.A10234.avg y)) = 0 := by
      unfold Audit.A10234.covN Audit.A10234.avg at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hnR)
    simpa [sq] using h1
  have hconst : ∀ i : Fin n, y i = Audit.A10234.avg y := by
    intro i
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hsq]
  have hdt : ∀ i j : Fin n, Audit.A10234.distTab y i j = 0 := by
    intro i j
    simp [Audit.A10234.distTab, hconst i, hconst j]
  have hdc : ∀ i j : Fin n, Audit.A10234.dc (Audit.A10234.distTab y) i j = 0 := by
    intro i j
    simp [Audit.A10234.dc, Audit.A10234.mean2, Audit.A10234.avg, hdt]
  have hemp : Audit.A10234.emp (Audit.A10234.distTab y) (Audit.A10234.distTab y) = 0 := by
    simp [Audit.A10234.emp, Audit.A10234.rawProd, Audit.A10234.mean2, Audit.A10234.avg, hdc]
  simp [Audit.A10234.sampleR, Audit.A10234.scaled, hemp]

theorem solution : Audit.A10234.claim_33 ↔ Audit.A10234s33.claim_1 := by
  constructor
  · intro h n hn x y hx hy
    by_cases hpos : 0 < Audit.A10234.covN x x * Audit.A10234.covN y y
    · rw [← sampleR_eq, ← pearN_eq hn x y hpos]
      exact h n hn x y hx hy hpos
    · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hvar_not : ¬ (0 < Audit.A10234s33.sampleVarianceSum x * Audit.A10234s33.sampleVarianceSum y) := by
        intro hv
        apply hpos
        rw [covN_self_eq, covN_self_eq, div_mul_div_comm, ← sq]
        exact div_pos hv (sq_pos_of_pos hnR)
      rw [Audit.A10234s33.sampleProductMomentCorrelation, ite_eq_right hvar_not, abs_zero, ← sampleR_eq]
      have hmul0 : Audit.A10234.covN x x * Audit.A10234.covN y y = 0 :=
        le_antisymm (not_lt.mp hpos) (mul_nonneg (covN_self_nonneg x) (covN_self_nonneg y))
      rcases mul_eq_zero.mp hmul0 with hx0 | hy0
      · exact sampleR_zero_of_covN_zero hn x y hx0
      · exact sampleR_zero_of_covN_zero_right hn x y hy0
  · intro h n hn x y hx hy hpos
    rw [sampleR_eq, pearN_eq hn x y hpos]
    exact h n hn x y hx hy

end Sub.S10234s33
