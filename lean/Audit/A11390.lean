import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Gauge
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11390

open scoped RealInnerProductSpace
open MeasureTheory

abbrev Az (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

def azValid (A : Set (Az n)) : Prop :=
  IsCompact (convexHull ℝ A) ∧ (∀ x ∈ convexHull ℝ A, -x ∈ convexHull ℝ A) ∧
  ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ convexHull ℝ A

noncomputable def azG (A : Set (Az n)) (x : Az n) : ℝ :=
  gauge (convexHull ℝ A) x

noncomputable def azDual (A : Set (Az n)) (w : Az n) : ℝ :=
  sSup ((fun a : Az n => ⟪w,a⟫) '' A)

noncomputable def azCost (A : Set (Az n)) (τ : ℝ) (y x : Az n) : ℝ :=
  (1/2 : ℝ) * ‖x-y‖ ^ 2 + τ * azG A x

def azAtoms (n : ℕ) : Set (Az n) :=
  {a | ∃ i : Fin n, ∃ u : ℂ, ‖u‖ = 1 ∧ a = EuclideanSpace.single i u}

noncomputable def azE (i : Fin n) : Az n := EuclideanSpace.single i 1

-- Theorem 1. The index k counts the nonnegative atomic terms in the representation.
def azBound (n k : ℕ) : Prop :=
  -- [REPAIR] Restrict to genuine norm bodies by the conditions after Definition 1.
  ∀ A : Set (Az n), azValid A →
  ∀ (x₀ : Az n) (a : Fin k → Az n) (c : Fin k → ℝ),
    (∀ j, a j ∈ A ∧ 0 ≤ c j) → x₀ = ∑ j, c j • a j →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (w xhat : Ω → Az n) (τ : ℝ),
    -- [REPAIR] Make the random variables measurable and the two expectations finite.
    -- This rules out using a default value of a Bochner integral at a nonintegrable input.
    Measurable w → Measurable xhat →
    Integrable (fun i => azDual A (w i)) P →
    Integrable (fun i => ‖xhat i - x₀‖ ^ 2) P →
    (∫ i, azDual A (w i) ∂P) ≤ τ →
    (∀ i x, azCost A τ (x₀ + w i) (xhat i) ≤ azCost A τ (x₀ + w i) x) →
    (1 / (n : ℝ)) * (∫ i, ‖xhat i - x₀‖ ^ 2 ∂P) ≤ (τ / (n : ℝ)) * azG A x₀

def claim_1 : Prop :=
  -- [REPAIR] Restrict to n ≥ 2 and a single nonnegative atomic term, an unambiguous
  -- sparse subcase of the paper. The counterexample works for arbitrarily large n.
  ∀ n : ℕ, 2 ≤ n → azBound n 1

theorem azHullUpper {n : ℕ} :
    convexHull ℝ (azAtoms n) ⊆ {x : Az n | ∑ j, ‖x j‖ ≤ 1} := by
  apply convexHull_min
  · rintro _ ⟨j, u, hu, rfl⟩
    change ∑ k, ‖EuclideanSpace.single j u k‖ ≤ 1
    simp [EuclideanSpace.single, apply_ite norm, hu]
  · intro x hx y hy a b ha hb hab
    change ∑ j, ‖x j‖ ≤ 1 at hx
    change ∑ j, ‖y j‖ ≤ 1 at hy
    change ∑ j, ‖(a • x + b • y) j‖ ≤ 1
    calc
      _ ≤ ∑ j, (a * ‖x j‖ + b * ‖y j‖) := by
        apply Finset.sum_le_sum
        intro j _
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        apply (norm_add_le _ _).trans
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * (∑ j, ‖x j‖) + b * (∑ j, ‖y j‖) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by rw [mul_one, mul_one, hab]

theorem azHullZero {n : ℕ} (i : Fin n) : (0 : Az n) ∈ convexHull ℝ (azAtoms n) := by
  have hp : azE i ∈ azAtoms n := ⟨i, 1, norm_one, rfl⟩
  have hm : -azE i ∈ azAtoms n := by
    refine ⟨i, -1, by simp, ?_⟩
    exact (PiLp.single_neg 2 i).symm
  rw [← midpoint_self_neg (R := ℝ) (x := azE i)]
  exact (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ hp)
    (subset_convexHull ℝ _ hm)

theorem azHullEq {n : ℕ} (i : Fin n) :
    convexHull ℝ (azAtoms n) = {x : Az n | ∑ j, ‖x j‖ ≤ 1} := by
  refine Set.Subset.antisymm azHullUpper ?_
  intro x hx
  change ∑ j, ‖x j‖ ≤ 1 at hx
  let w : Option (Fin n) → ℝ := fun
    | none => 1 - ∑ j, ‖x j‖
    | some j => ‖x j‖
  let z : Option (Fin n) → Az n := fun
    | none => 0
    | some j => EuclideanSpace.single j (NormedSpace.normalize (x j))
  have hw : ∀ j ∈ Finset.univ, 0 ≤ w j := by
    rintro (_ | j) _
    · exact sub_nonneg.mpr hx
    · exact norm_nonneg _
  have hsum : ∑ j, w j = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel 1 _
  have hz : ∀ j ∈ Finset.univ, z j ∈ convexHull ℝ (azAtoms n) := by
    rintro (_ | j) _
    · exact azHullZero i
    · by_cases hj : x j = 0
      · have hzj : z (some j) = 0 := by
          apply (PiLp.single_eq_zero_iff 2 j).mpr
          simp [hj]
        rw [hzj]
        exact azHullZero i
      · exact subset_convexHull ℝ _ ⟨j, _, NormedSpace.norm_normalize hj, rfl⟩
  have hrepr : (∑ j, w j • z j) = x := by
    rw [Fintype.sum_option]
    change (1 - ∑ j, ‖x j‖) • (0 : Az n) +
      (∑ j, ‖x j‖ • EuclideanSpace.single j (NormedSpace.normalize (x j))) = x
    rw [smul_zero, zero_add]
    apply PiLp.ext
    intro k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [EuclideanSpace.single, smul_ite]
  rw [← hrepr]
  exact (convex_convexHull ℝ (azAtoms n)).sum_mem hw hsum hz

theorem azValidAtoms {n : ℕ} (i : Fin n) : azValid (azAtoms n) := by
  have hc : Continuous (fun x : Az n => ∑ j, ‖x j‖) :=
    continuous_finsetSum _ fun j _ => (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) j).norm
  refine ⟨?_, ?_, ?_⟩
  · apply (isCompact_closedBall (0 : Az n) 1).of_isClosed_subset
    · rw [azHullEq i]
      exact isClosed_le hc continuous_const
    · refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨j, u, hu, rfl⟩
      simp [Metric.mem_closedBall, EuclideanSpace.single, hu]
  · rw [azHullEq i]
    intro x hx
    simpa using hx
  · have hopen : IsOpen {x : Az n | ∑ j, ‖x j‖ < 1} := isOpen_lt hc continuous_const
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
    rw [azHullEq i]
    refine ⟨r, hr, ?_⟩
    intro x hx
    have hlt : ∑ j, ‖x j‖ < 1 := hb hx
    exact hlt.le

theorem azLower {n : ℕ} (i : Fin n) (h : azValid (azAtoms n)) :
    (∀ x, ‖x‖ ≤ azG (azAtoms n) x) ∧ (∀ c : ℝ, azG (azAtoms n) (c • azE i) = |c|) ∧
    (∀ c : ℝ, azDual (azAtoms n) (c • azE i) = |c|) ∧ ‖azE i‖ = 1 ∧ azE i ∈ azAtoms n := by
  have unit : ∀ a ∈ azAtoms n, ‖a‖ = 1 := by
    rintro _ ⟨j, u, hu, rfl⟩
    rw [EuclideanSpace.single, PiLp.norm_single, hu]
  have he : azE i ∈ azAtoms n := ⟨i, 1, norm_one, rfl⟩
  have heNorm := unit _ he
  have lower : ∀ x, ‖x‖ ≤ azG (azAtoms n) x := by
    obtain ⟨r, hr, hsub⟩ := h.2.2
    have habs : Absorbent ℝ (convexHull ℝ (azAtoms n)) :=
      absorbent_nhds_zero (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hsub)
    have hball : convexHull ℝ (azAtoms n) ⊆ Metric.closedBall 0 1 := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      intro a ha
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (unit a ha).le
    intro x
    simpa only [div_one, azG] using
      (le_gauge_of_subset_closedBall (x := x) habs zero_le_one hball)
  have signed : ∀ c : ℝ, ∃ a ∈ azAtoms n, c • azE i = |c| • a := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact ⟨azE i, he, by rw [abs_of_nonneg hc]⟩
    · refine ⟨-azE i, ⟨i, -1, by rw [norm_neg, norm_one], ?_⟩, ?_⟩
      · rw [azE, EuclideanSpace.single, EuclideanSpace.single, PiLp.single_neg]
      · rw [abs_of_nonpos hc, neg_smul, smul_neg, neg_neg]
  refine ⟨lower, ?_, ?_, heNorm, he⟩
  · intro c
    obtain ⟨a, ha, hac⟩ := signed c
    apply le_antisymm
    · exact gauge_le_of_mem (abs_nonneg c) ⟨a, subset_convexHull ℝ _ ha, hac.symm⟩
    · simpa only [norm_smul, Real.norm_eq_abs, heNorm, mul_one] using lower (c • azE i)
  · intro c
    unfold azDual
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · obtain ⟨a, ha, hac⟩ := signed c
      refine ⟨a, ha, ?_⟩
      change ⟪c • azE i, a⟫ = |c|
      rw [hac, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, unit a ha, mul_one, mul_one]
    · rintro _ ⟨a, ha, rfl⟩
      simpa only [norm_smul, Real.norm_eq_abs, heNorm, unit a ha, mul_one] using
        real_inner_le_norm (c • azE i) a

theorem azLineCost {n : ℕ} (A : Set (Az n)) (e : Az n) (he : ‖e‖ = 1)
    (hl : ∀ x, ‖x‖ ≤ azG A x) (hq : ∀ c : ℝ, azG A (c • e) = |c|)
    (t a : ℝ) (hr : |t-a| ≤ 3) (ha : (t-a)*a = 3*|a|) (x : Az n) :
    azCost A 3 (t • e) (a • e) + (1/2 : ℝ) * ‖x - a • e‖ ^ 2 ≤ azCost A 3 (t • e) x := by
  have hi : |⟪x, e⟫| ≤ ‖x‖ := by
    simpa only [he, mul_one] using abs_real_inner_le_norm x e
  have hb : (t - a) * ⟪x, e⟫ ≤ 3 * azG A x := calc
    (t - a) * ⟪x, e⟫ ≤ |(t - a) * ⟪x, e⟫| := le_abs_self _
    _ = |t - a| * |⟪x, e⟫| := abs_mul _ _
    _ ≤ 3 * ‖x‖ := mul_le_mul hr hi (abs_nonneg _) (by norm_num)
    _ ≤ 3 * azG A x := mul_le_mul_of_nonneg_left (hl x) (by norm_num)
  unfold azCost
  rw [hq a, ← sub_smul, norm_sub_sq_real x (a • e), norm_sub_sq_real x (t • e)]
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
  nlinarith only [ha, hb]

noncomputable def azLaw : Measure (Fin 8) :=
  (8 : ENNReal)⁻¹ • Measure.count

theorem azProb : IsProbabilityMeasure azLaw := by
  constructor
  have hc : Measure.count (Set.univ : Set (Fin 8)) = 8 := by
    simp
  rw [azLaw, smul_apply, hc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem azMean (f : Fin 8 → ℝ) :
    (∫ i, f i ∂azLaw) = (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7)/8 := by
  rw [azLaw, integral_smul_measure, integral_count, Fin.sum_univ_eight]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem azMeanVec {n : ℕ} (f : Fin 8 → Az n) :
    (∫ i, f i ∂azLaw) = (1/8 : ℝ) • (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7) := by
  rw [azLaw, integral_smul_measure, integral_count, Fin.sum_univ_eight]
  norm_num

def azNoise (j : Fin 8) : ℝ := if j = 0 then 8 else if j = 1 then -8 else 0

def azOut (j : Fin 8) : ℝ := if j = 0 then 6 else if j = 1 then -4 else 0

theorem azCentered (e : Az n) :
    (∫ j, azNoise j • e ∂azLaw) = 0 := by
  rw [azMeanVec]
  norm_num [azNoise, neg_smul]

theorem azMin (i : Fin n) (hv : azValid (azAtoms n)) (j : Fin 8) (x : Az n) :
    azCost (azAtoms n) 3 (azE i + azNoise j • azE i) (azOut j • azE i) ≤
    azCost (azAtoms n) 3 (azE i + azNoise j • azE i) x := by
  obtain ⟨hl, hq, _, he, _⟩ := azLower i hv
  have hr : |(1 + azNoise j) - azOut j| ≤ 3 ∧
      ((1 + azNoise j) - azOut j) * azOut j = 3 * |azOut j| := by
    unfold azNoise azOut
    split_ifs <;> norm_num
  have step := azLineCost _ _ he hl hq _ _ hr.1 hr.2 x
  rw [add_smul, one_smul] at step
  exact le_trans (le_add_of_nonneg_right (by positivity)) step

-- A centered noise law on eight outcomes. The dual norm has expectation 2.
-- At τ=3 the exact expected squared error is 7, versus an unscaled bound of 3.
theorem refute_claim_1 : ¬ claim_1 := by
  suffices bad : ∀ n : ℕ, 2 ≤ n → ¬ azBound n 1 from
    fun h => bad 100 (by norm_num) (h 100 (by norm_num))
  intro n hn₂
  let i : Fin n := ⟨0, by omega⟩
  have hv := azValidAtoms i
  intro h
  have : IsProbabilityMeasure azLaw := azProb
  obtain ⟨_, hg, hd, he, hm⟩ := azLower i hv
  have hnoise : (∫ j, azDual (azAtoms n) (azNoise j • azE i) ∂azLaw) = 2 := by
    rw [azMean]
    simp only [hd]
    norm_num [azNoise]
  have herr : (∫ j, ‖azOut j • azE i - azE i‖ ^ 2 ∂azLaw) = 7 := by
    have hcalc (j : Fin 8) : ‖azOut j • azE i - azE i‖ ^ 2 = (azOut j - 1) ^ 2 := by
      rw [show azOut j • azE i - azE i = (azOut j - 1) • azE i by rw [sub_smul, one_smul],
        norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    rw [azMean]
    simp only [hcalc]
    norm_num [azOut]
  have hx : azG (azAtoms n) (azE i) = 1 := by
    simpa using hg 1
  have hh := h (azAtoms n) hv (azE i) (fun _ => azE i) (fun _ => 1)
    (fun _ => ⟨hm, zero_le_one⟩) (by simp)
    (Fin 8) azLaw (fun j => azNoise j • azE i) (fun j => azOut j • azE i) 3
    (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite Integrable.of_finite (by rw [hnoise]; norm_num) (azMin i hv)
  rw [herr, hx, mul_one, div_mul_eq_mul_div, one_mul] at hh
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have gap : (3 : ℝ) / n < 7 / n := (div_lt_div_iff_of_pos_right hn).mpr (by norm_num)
  exact gap.not_ge hh

end Audit.A11390
