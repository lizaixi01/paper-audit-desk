import Mathlib
import Audit.A10234
import Audit.A10234s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s38

private lemma avg_eq {n : ℕ} (f : Fin n → ℝ) :
    Audit.A10234.avg f = (1 / (n : ℝ)) * ∑ i : Fin n, f i := by
  unfold Audit.A10234.avg; ring

private lemma mean2_eq {n : ℕ} (a : Audit.A10234.Tab n) :
    Audit.A10234.mean2 a = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, a i j := by
  unfold Audit.A10234.mean2 Audit.A10234.avg
  rw [← Finset.sum_div, div_div, sq]
  ring

private lemma alphaTab2_eq {n : ℕ} (x : Fin n → ℝ) :
    Audit.A10234.alphaTab 2 x = Audit.A10234s38.squaredDistance x := by
  ext i j
  unfold Audit.A10234.alphaTab Audit.A10234s38.squaredDistance
  rw [Real.dist_eq, Real.rpow_two, sq_abs]

private lemma emp_alphaTab2_eq {n : ℕ} (x y : Fin n → ℝ) :
    Audit.A10234.emp (Audit.A10234.alphaTab 2 x) (Audit.A10234.alphaTab 2 y) =
      Audit.A10234s38.empiricalDistanceCovSqExp2 x y := by
  unfold Audit.A10234.emp Audit.A10234.rawProd Audit.A10234.dc
    Audit.A10234s38.empiricalDistanceCovSqExp2 Audit.A10234s38.doubleCenteredSquaredDistance
    Audit.A10234s38.squaredDistanceRowMean Audit.A10234s38.squaredDistanceColMean
    Audit.A10234s38.squaredDistanceGrandMean
  simp only [mean2_eq, avg_eq, alphaTab2_eq]

private lemma covN_eq {n : ℕ} (x y : Fin n → ℝ) :
    Audit.A10234.covN x y = Audit.A10234s38.sampleCovariance x y := by
  unfold Audit.A10234.covN Audit.A10234s38.sampleCovariance Audit.A10234s38.sampleMean
  simp only [avg_eq]

private lemma covN_self_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ Audit.A10234.covN x x := by
  unfold Audit.A10234.covN Audit.A10234.avg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg n)

private lemma sampleR_alphaTab2_eq {n : ℕ} (x y : Fin n → ℝ) :
    Audit.A10234.sampleR (Audit.A10234.alphaTab 2 x) (Audit.A10234.alphaTab 2 y) =
      Audit.A10234s38.empiricalDistanceCorrExp2 x y := by
  unfold Audit.A10234.sampleR Audit.A10234.scaled
    Audit.A10234s38.empiricalDistanceCorrExp2 Audit.A10234s38.empiricalDistanceVarSqExp2
  simp only [emp_alphaTab2_eq, gt_iff_lt]
  by_cases h : 0 < Audit.A10234s38.empiricalDistanceCovSqExp2 x x *
      Audit.A10234s38.empiricalDistanceCovSqExp2 y y
  · simp [h]
  · simp [h]

private lemma pop_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) :
    Audit.A10234s38.populationDistanceCorrExp2 μ X Y =
      |Audit.A10234s38.populationCorrelation μ X Y| := by
  unfold Audit.A10234s38.populationDistanceCorrExp2 Audit.A10234s38.populationCorrelation
    Audit.A10234s38.populationDistanceVarSqExp2 Audit.A10234s38.populationDistanceCovSqExp2
    Audit.A10234s38.populationVariance
  set a := Audit.A10234s38.populationCovariance μ X X
  set b := Audit.A10234s38.populationCovariance μ Y Y
  set c := Audit.A10234s38.populationCovariance μ X Y
  have ha : 0 ≤ a := by
    dsimp only [a]; unfold Audit.A10234s38.populationCovariance
    exact MeasureTheory.integral_nonneg fun _ => mul_self_nonneg _
  have hb : 0 ≤ b := by
    dsimp only [b]; unfold Audit.A10234s38.populationCovariance
    exact MeasureTheory.integral_nonneg fun _ => mul_self_nonneg _
  by_cases hab : 0 < a * b
  · have hpos : 0 < 4 * a ^ 2 * (4 * b ^ 2) := by
      have : 4 * a ^ 2 * (4 * b ^ 2) = 16 * (a * b) ^ 2 := by ring
      rw [this]; positivity
    rw [ite_eq_left hpos, ite_eq_left hab]
    have hsq : Real.sqrt (4 * a ^ 2 * (4 * b ^ 2)) = 4 * (a * b) := by
      rw [show 4 * a ^ 2 * (4 * b ^ 2) = (4 * (a * b)) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [hsq, show 4 * c ^ 2 / (4 * (a * b)) = c ^ 2 / (a * b) by field_simp,
      Real.sqrt_div (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hnot : ¬ (0 < 4 * a ^ 2 * (4 * b ^ 2)) := by
      have h0 : a * b = 0 := le_antisymm (not_lt.mp hab) (mul_nonneg ha hb)
      have : 4 * a ^ 2 * (4 * b ^ 2) = 16 * (a * b) ^ 2 := by ring
      rw [this, h0]; norm_num
    rw [ite_eq_right hnot, ite_eq_right hab, abs_zero]

private lemma emp_zero_of_covN_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hzero : Audit.A10234.covN x x = 0) :
    Audit.A10234.emp (Audit.A10234.alphaTab 2 x) (Audit.A10234.alphaTab 2 x) = 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, (x i - Audit.A10234.avg x) ^ 2 = 0 := by
    have h1 : (∑ i : Fin n, (x i - Audit.A10234.avg x) * (x i - Audit.A10234.avg x)) = 0 := by
      unfold Audit.A10234.covN Audit.A10234.avg at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hnR)
    simpa [sq] using h1
  have hconst : ∀ i : Fin n, x i = Audit.A10234.avg x := fun i => by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hsq]
  have hdt : ∀ i j : Fin n, Audit.A10234.alphaTab 2 x i j = 0 := fun i j => by
    simp [Audit.A10234.alphaTab, hconst i, hconst j]
  have hdc : ∀ i j : Fin n, Audit.A10234.dc (Audit.A10234.alphaTab 2 x) i j = 0 := fun i j => by
    simp [Audit.A10234.dc, Audit.A10234.mean2, Audit.A10234.avg, hdt]
  simp [Audit.A10234.emp, Audit.A10234.rawProd, Audit.A10234.mean2, Audit.A10234.avg, hdc]

theorem solution : Audit.A10234.claim_38 ↔ Audit.A10234s38.claim_1 := by
  constructor
  · intro h n hn Ω _ μ _ X Y _ _
    refine ⟨pop_eq μ X Y, ?_⟩
    intro x y
    rcases h n hn x y with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← sampleR_alphaTab2_eq]
      by_cases hpos : 0 < Audit.A10234.covN x x * Audit.A10234.covN y y
      · rw [h1 hpos]
        unfold Audit.A10234.pearN Audit.A10234s38.sampleCorrelation
        simp only [covN_eq] at hpos ⊢
        rw [ite_eq_left hpos]
      · unfold Audit.A10234s38.sampleCorrelation
        rw [← covN_eq, ← covN_eq, ite_eq_right hpos, abs_zero]
        have hmul0 : Audit.A10234.covN x x * Audit.A10234.covN y y = 0 :=
          le_antisymm (not_lt.mp hpos) (mul_nonneg (covN_self_nonneg x) (covN_self_nonneg y))
        rcases mul_eq_zero.mp hmul0 with hx0 | hy0
        · simp [Audit.A10234.sampleR, Audit.A10234.scaled, emp_zero_of_covN_zero hn x hx0]
        · simp [Audit.A10234.sampleR, Audit.A10234.scaled, emp_zero_of_covN_zero hn y hy0]
    · unfold Audit.A10234s38.empiricalDistanceCovExp2
      rw [← emp_alphaTab2_eq, ← covN_eq]
      exact h2
  · intro h n hn x y
    have hsub := (h n hn PUnit (MeasureTheory.Measure.dirac PUnit.unit)
      (fun _ => 0) (fun _ => 0) (by simp) (by simp)).2 x y
    rcases hsub with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro hpos
      rw [sampleR_alphaTab2_eq, h1]
      unfold Audit.A10234.pearN Audit.A10234s38.sampleCorrelation
      simp only [covN_eq] at hpos ⊢
      rw [ite_eq_left hpos]
    · rw [emp_alphaTab2_eq, covN_eq]
      exact h2

end Sub.S10234s38
