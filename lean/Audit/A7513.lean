import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7513

-- Partial resubmission for arXiv:0801.1095v3 (A6738):
--   claim_1 : Lemma B.3 (Dantzig cone inequality with global setup + high-probability dual bound)
--   skipped : Lemma 4.1 (untypeable dimensional misprint: P_{01} in R^M on R^n columns of X_{J_{01}})

-- ============================================================================
-- Part 1: Canonical definitions for Bickel-Ritov-Tsybakov (arXiv:0801.1095v3)
-- ============================================================================

noncomputable def l1Norm {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, |x j|

noncomputable def linfNorm {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  sSup (insert (0 : ℝ) (Set.range fun j : Fin M => |x j|))

noncomputable def support {M : ℕ} (x : Fin M → ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter (fun j => x j ≠ 0)

noncomputable def restrictVec {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) : Fin M → ℝ := by
  classical
  exact fun j => if j ∈ J then x j else 0

noncomputable def empNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (v i) ^ 2) / (n : ℝ)

noncomputable def empNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (empNormSq v)

noncomputable def colNorm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (j : Fin M) : ℝ :=
  empNorm (fun i => X i j)

noncomputable def fMax {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) : ℝ :=
  sSup (insert (0 : ℝ) (Set.range (colNorm X)))

def InDantzigSet {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    (r : ℝ) (β : Fin M → ℝ) : Prop :=
  ∀ j : Fin M, |dotProduct (fun i => X i j) (y - X.mulVec β) / ((n : ℝ) * colNorm X j)| ≤ r

def IsDantzigSol {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    (r : ℝ) (βD : Fin M → ℝ) : Prop :=
  InDantzigSet X y r βD ∧ ∀ β : Fin M → ℝ, InDantzigSet X y r β → l1Norm βD ≤ l1Norm β

def IsIIDGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (σ : ℝ) (W : Fin n → Ω → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun W μ ∧
  ∀ i : Fin n, ProbabilityTheory.HasLaw (W i) (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ

noncomputable def lassoR (n M : ℕ) (A σ : ℝ) : ℝ :=
  A * σ * Real.sqrt (Real.log (M : ℝ) / (n : ℝ))

-- ============================================================================
-- Part 2: Formal statement of Lemma B.3
-- ============================================================================

-- Lemma B.3
def claim_1 : Prop :=
  (∀ (n M : ℕ) (r : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ) (β βD : Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 0 < r → (∀ j : Fin M, 0 < colNorm X j) →
    InDantzigSet X y r β → IsDantzigSol X y r βD →
    l1Norm (restrictVec (support β)ᶜ (βD - β)) ≤ l1Norm (restrictVec (support β) (βD - β))) ∧
  (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (f : Fin n → ℝ)
    (W : Fin n → Ω → ℝ) (βD : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 0 < σ → Real.sqrt 2 < A →
    (∀ j : Fin M, 0 < colNorm X j) →
    IsIIDGaussian μ σ W →
    (∀ ω, IsDantzigSol X (f + fun i => W i ω) (lassoR n M A σ) (βD ω)) →
    1 - (M : ℝ) ^ (1 - A ^ 2 / 2) ≤
      μ.real { ω |
        linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec (βD ω)) / (n : ℝ)) ≤
          2 * lassoR n M A σ * fMax X })

-- ============================================================================
-- Part 3: Auxiliary norm and Gaussian tail lemmas
-- ============================================================================

private lemma empNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ empNormSq v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)

private lemma empNorm_sq {n : ℕ} (v : Fin n → ℝ) : (empNorm v) ^ 2 = empNormSq v :=
  Real.sq_sqrt (empNormSq_nonneg v)

private lemma linfNorm_le_iff {M : ℕ} {x : Fin M → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    linfNorm x ≤ c ↔ ∀ j : Fin M, |x j| ≤ c := by
  unfold linfNorm
  have hne : (insert (0 : ℝ) (Set.range fun j : Fin M => |x j|)).Nonempty :=
    ⟨0, Set.mem_insert 0 _⟩
  rw [csSup_le_iff ((Set.finite_range _).insert 0).bddAbove hne]
  constructor
  · intro h j; exact h _ (Set.mem_insert_of_mem 0 (Set.mem_range_self j))
  · intro h t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨j, rfl⟩
    · exact hc
    · exact h j

private lemma colNorm_le_fMax {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (j : Fin M) :
    colNorm X j ≤ fMax X := by
  unfold fMax
  exact le_csSup ((Set.finite_range _).insert 0).bddAbove (Set.mem_insert_of_mem 0 (Set.mem_range_self j))

private lemma fMax_nonneg {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) : 0 ≤ fMax X := by
  unfold fMax
  exact le_csSup ((Set.finite_range _).insert 0).bddAbove (Set.mem_insert 0 _)

private lemma l1Norm_restrict_add_compl {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) :
    l1Norm (restrictVec J x) + l1Norm (restrictVec Jᶜ x) = l1Norm x := by
  classical
  unfold l1Norm restrictVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J
  · simp [hj]
  · simp [hj]

private lemma l1Norm_restrict_eq_sum {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) :
    l1Norm (restrictVec J x) = ∑ j ∈ J, |x j| := by
  classical
  unfold l1Norm restrictVec
  have h1 : ∑ j ∈ Finset.univ, |if j ∈ J then x j else 0| =
      ∑ j ∈ Finset.univ, if j ∈ J then |x j| else 0 :=
    Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  congr 1; ext j; simp

private lemma hasLaw_sum_gaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {σ : ℝ} {W : Fin n → Ω → ℝ} (hW : IsIIDGaussian μ σ W) (a : Fin n → ℝ) :
    ∀ s : Finset (Fin n),
      ProbabilityTheory.HasLaw (fun ω => ∑ i ∈ s, a i * W i ω)
        (ProbabilityTheory.gaussianReal 0 ⟨(∑ i ∈ s, (a i) ^ 2) * σ ^ 2,
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg σ)⟩) μ := by
  classical
  have hscaled_indep : ProbabilityTheory.iIndepFun (fun i ω => a i * W i ω) μ :=
    hW.1.comp (fun i x => a i * x) (fun i => measurable_const.mul measurable_id)
  have hscaled_law : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (fun ω => a i * W i ω)
        (ProbabilityTheory.gaussianReal 0 ⟨(a i) ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩) μ := by
    intro i
    have h := ProbabilityTheory.gaussianReal_const_mul (hW.2 i) (a i)
    have hlaw_eq :
        ProbabilityTheory.gaussianReal 0 ⟨(a i) ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ =
          ProbabilityTheory.gaussianReal (a i * 0) (⟨(a i) ^ 2, sq_nonneg _⟩ * ⟨σ ^ 2, sq_nonneg σ⟩) := by
      congr 1; ring
    rw [hlaw_eq]
    exact h
  intro s; induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, zero_mul]
    have hlaw_eq' :
        ProbabilityTheory.gaussianReal 0 ⟨0, by positivity⟩ = MeasureTheory.Measure.dirac 0 := by
      rw [show (⟨0, by positivity⟩ : NNReal) = 0 from Subtype.ext rfl]
      exact ProbabilityTheory.gaussianReal_zero_var 0
    rw [hlaw_eq']
    exact ⟨aemeasurable_const, by rw [MeasureTheory.Measure.map_const, MeasureTheory.measure_univ, one_smul]⟩
  | insert i s hi ih =>
    have hind : ProbabilityTheory.IndepFun (fun ω => ∑ j ∈ s, a j * W j ω) (fun ω => a i * W i ω) μ := by
      have h := hscaled_indep.indepFun_finsetSum_of_notMem₀ (fun j => (hscaled_law j).aemeasurable) hi
      convert h using 1
      ext ω; exact (Finset.sum_apply ω s (fun j ω => a j * W j ω)).symm
    have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind ih (hscaled_law i)
    have hfun : (fun ω => ∑ j ∈ insert i s, a j * W j ω) =
        (fun ω => ∑ j ∈ s, a j * W j ω) + (fun ω => a i * W i ω) := by
      ext ω; simp only [Finset.sum_insert hi, Pi.add_apply]; ring
    have hlaw_eq :
        ProbabilityTheory.gaussianReal 0 ⟨(∑ j ∈ insert i s, (a j) ^ 2) * σ ^ 2,
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg σ)⟩ =
          ProbabilityTheory.gaussianReal (0 + 0)
            (⟨(∑ j ∈ s, (a j) ^ 2) * σ ^ 2, mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg σ)⟩ +
             ⟨(a i) ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩) := by
      congr 1
      · ring
      · apply Subtype.ext
        change (∑ j ∈ insert i s, (a j) ^ 2) * σ ^ 2 = (∑ j ∈ s, (a j) ^ 2) * σ ^ 2 + (a i) ^ 2 * σ ^ 2
        rw [Finset.sum_insert hi]; ring
    rw [hfun, hlaw_eq]
    exact ⟨ih.aemeasurable.add (hscaled_law i).aemeasurable, hadd⟩

private lemma gaussianReal_abs_ge_le {v : NNReal} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.gaussianReal 0 v).real { x : ℝ | t ≤ |x| } ≤
      Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let P := ProbabilityTheory.gaussianReal 0 v
  have hsym : ∀ s : Set ℝ, MeasurableSet s → P.real (Neg.neg ⁻¹' s) = P.real s := fun s hs => by
    have hmap : P.map (fun x => -x) = P := by
      simpa [P] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
    congr 1
    rw [← MeasureTheory.Measure.map_apply measurable_neg hs, hmap]
  have hsplit : { x : ℝ | t ≤ |x| } = Set.Ici t ∪ Set.Iic (-t) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
    constructor
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
  have hneg_Ici : Neg.neg ⁻¹' Set.Ici t = Set.Iic (-t) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
  have hle2 : P.real { x : ℝ | t ≤ |x| } ≤ 2 * P.real (Set.Ici t) := by
    rw [hsplit]
    have hu := MeasureTheory.measureReal_union_le (μ := P) (Set.Ici t) (Set.Iic (-t))
    have h2 : P.real (Set.Iic (-t)) = P.real (Set.Ici t) := by
      rw [← hneg_Ici, hsym (Set.Ici t) measurableSet_Ici]
    linarith
  have hhalf : P.real (Set.Ici 0) = 1 / 2 := by
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iio 0 = Set.univ := Set.Ici_union_Iio
    have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) := Set.disjoint_left.mpr fun x h1 h2 => by
      simp at h1 h2; linarith
    have hadd : P.real (Set.Ici 0) + P.real (Set.Iio 0) = 1 := by
      rw [← MeasureTheory.measureReal_union hdisj measurableSet_Iio, hunion]
      simp [P]
    have h0null : P.real {0} = 0 := by
      dsimp only [P]
      rw [MeasureTheory.measureReal_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]
      simp
    have hIic : P.real (Set.Iic 0) = P.real (Set.Iio 0) := by
      have heq : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
        ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
        exact le_iff_lt_or_eq
      rw [heq, MeasureTheory.measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton 0), h0null, add_zero]
    have hsym0 : P.real (Set.Iic 0) = P.real (Set.Ici 0) := by
      have : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext x; simp
      rw [← this, hsym _ measurableSet_Ici]
    linarith
  have hIci_le : P.real (Set.Ici t) ≤ Real.exp (-(t ^ 2) / (2 * (v : ℝ))) * P.real (Set.Ici 0) := by
    dsimp only [P]
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Set.Ici t),
        ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Set.Ici 0),
        ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Ici fun x _ =>
          ProbabilityTheory.gaussianPDFReal_nonneg 0 v x),
        ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Ici fun x _ =>
          ProbabilityTheory.gaussianPDFReal_nonneg 0 v x)]
    have hpt : ∀ x ∈ Set.Ici t,
        ProbabilityTheory.gaussianPDFReal 0 v x ≤
          Real.exp (-(t ^ 2) / (2 * (v : ℝ))) * ProbabilityTheory.gaussianPDFReal 0 v (x - t) := by
      intro x hx
      rw [Set.mem_Ici] at hx
      simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero]
      have hmul : Real.exp (-(t ^ 2) / (2 * (v : ℝ))) *
            ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - t) ^ 2 / (2 * (v : ℝ)))) =
          (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp ((-(t ^ 2) - (x - t) ^ 2) / (2 * (v : ℝ))) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hint1 : MeasureTheory.IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 v) (Set.Ici t) :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn
    have hint2 : MeasureTheory.IntegrableOn
        (fun x => Real.exp (-(t ^ 2) / (2 * (v : ℝ))) * ProbabilityTheory.gaussianPDFReal 0 v (x - t))
        (Set.Ici t) := by
      refine MeasureTheory.Integrable.const_mul ?_ _
      exact ((ProbabilityTheory.integrable_gaussianPDFReal 0 v).comp_sub_right t).integrableOn
    have hmono := MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ici hpt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hshift : ∫ x in Set.Ici t, ProbabilityTheory.gaussianPDFReal 0 v (x - t) =
        ∫ u in Set.Ici 0, ProbabilityTheory.gaussianPDFReal 0 v u := by
      have hcomp := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
        (fun u => Set.indicator (Set.Ici 0) (ProbabilityTheory.gaussianPDFReal 0 v) u) t
      simp only [← MeasureTheory.integral_indicator measurableSet_Ici]
      rw [← hcomp]
      congr 1; ext x; by_cases hx : t ≤ x
      · simp [Set.indicator, hx, show (0 : ℝ) ≤ x - t by linarith]
      · simp [Set.indicator, hx, show ¬ ((0 : ℝ) ≤ x - t) by linarith]
    rw [hshift] at hmono; exact hmono
  rw [hhalf] at hIci_le; linarith

private lemma prob_noise_event {n M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (hM : 2 ≤ M) {σ c r : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hr : 0 < r)
    (X : Matrix (Fin n) (Fin M) ℝ) (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {W : Fin n → Ω → ℝ} (hW : IsIIDGaussian μ σ W) :
    1 - (M : ℝ) * Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) ≤
      μ.real { ω | ∀ j : Fin M, |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| ≤ c * r * colNorm X j } := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let E : Fin M → Set Ω := fun j =>
    { ω | c * r * colNorm X j < |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| }
  let good : Set Ω :=
    { ω | ∀ j : Fin M, |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| ≤ c * r * colNorm X j }
  have hcompl : goodᶜ = ⋃ j : Fin M, E j := by
    ext ω; simp only [good, E, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, not_forall, not_le]
  have hE_le : ∀ j : Fin M, μ.real (E j) ≤ Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) := by
    intro j
    let a : Fin n → ℝ := fun i => X i j / (n : ℝ)
    have hlaw := hasLaw_sum_gaussian μ hW a Finset.univ
    have hsum_eq : (fun ω => dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)) =
        (fun ω => ∑ i : Fin n, a i * W i ω) := by
      ext ω; simp only [dotProduct, a, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    have ha_sq : (∑ i : Fin n, (a i) ^ 2) * σ ^ 2 = (colNorm X j) ^ 2 * σ ^ 2 / (n : ℝ) := by
      have hcn : (colNorm X j) ^ 2 = (∑ i : Fin n, (X i j) ^ 2) / (n : ℝ) := empNorm_sq _
      simp only [a, div_pow, ← Finset.sum_div, hcn]; field_simp
    let v : NNReal := ⟨(∑ i : Fin n, (a i) ^ 2) * σ ^ 2,
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg σ)⟩
    have hv_val : (v : ℝ) = (colNorm X j) ^ 2 * σ ^ 2 / (n : ℝ) := ha_sq
    have hv_ne : v ≠ 0 := by
      intro h0; have : (v : ℝ) = 0 := congrArg (Subtype.val : NNReal → ℝ) h0
      rw [hv_val] at this
      have hpos : 0 < (colNorm X j) ^ 2 * σ ^ 2 / (n : ℝ) := by have := hcol j; positivity
      linarith
    have hsub : E j ⊆ (fun ω => ∑ i : Fin n, a i * W i ω) ⁻¹' { x : ℝ | c * r * colNorm X j ≤ |x| } := by
      intro ω hω; simp only [E, Set.mem_setOf_eq, Set.mem_preimage] at hω ⊢
      rw [← congrFun hsum_eq ω]; exact le_of_lt hω
    have hmeas_set : MeasurableSet { x : ℝ | c * r * colNorm X j ≤ |x| } :=
      measurableSet_le measurable_const measurable_abs
    have hmap_eq : μ.real ((fun ω => ∑ i : Fin n, a i * W i ω) ⁻¹' { x : ℝ | c * r * colNorm X j ≤ |x| }) =
        (ProbabilityTheory.gaussianReal 0 v).real { x : ℝ | c * r * colNorm X j ≤ |x| } := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
      congr 1
      rw [← hlaw.map_eq, MeasureTheory.Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_set]
    have hmono := MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)
    rw [hmap_eq] at hmono
    have htail := gaussianReal_abs_ge_le hv_ne (by have := hcol j; positivity : 0 ≤ c * r * colNorm X j)
    have hexp_eq : -((c * r * colNorm X j) ^ 2) / (2 * (v : ℝ)) =
        -((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2) := by
      rw [hv_val]; have hcj := ne_of_gt (hcol j); field_simp
    rw [hexp_eq] at htail
    exact hmono.trans htail
  have huniv : (1 : ℝ) ≤ μ.real good + μ.real goodᶜ := by
    have h1 : (1 : ℝ) = μ.real Set.univ := by simp
    rw [h1, ← Set.union_compl_self good]
    exact MeasureTheory.measureReal_union_le good goodᶜ
  have hcompl_le : μ.real goodᶜ ≤ (M : ℝ) * Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) := by
    rw [hcompl]
    have hbiu : (⋃ j : Fin M, E j) = ⋃ j ∈ (Finset.univ : Finset (Fin M)), E j := by ext ω; simp
    rw [hbiu]
    calc μ.real (⋃ j ∈ (Finset.univ : Finset (Fin M)), E j)
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin M)), μ.real (E j) :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin M)), Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) :=
          Finset.sum_le_sum fun j _ => hE_le j
      _ = (M : ℝ) * Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private lemma lassoR_pos {n M : ℕ} {A σ : ℝ} (hn : 1 ≤ n) (hM : 2 ≤ M) (hA : 0 < A) (hσ : 0 < σ) :
    0 < lassoR n M A σ := by
  unfold lassoR
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

private lemma lassoR_sq {n M : ℕ} {A σ : ℝ} (hn : 1 ≤ n) (hM : 2 ≤ M) :
    (lassoR n M A σ) ^ 2 = A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ)) := by
  unfold lassoR
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog hn0)]

private lemma prob_eventB {n M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (hM : 2 ≤ M) {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    (X : Matrix (Fin n) (Fin M) ℝ) (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {W : Fin n → Ω → ℝ} (hW : IsIIDGaussian μ σ W) :
    1 - (M : ℝ) ^ (1 - A ^ 2 / 2) ≤
      μ.real { ω | ∀ j : Fin M,
        |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| ≤ lassoR n M A σ * colNorm X j } := by
  have hr := lassoR_pos hn hM hA hσ
  have h := prob_noise_event μ hn hM hσ one_pos hr X hcol hW
  simp only [one_mul] at h
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_eq : (M : ℝ) * Real.exp (-((n : ℝ) * (lassoR n M A σ) ^ 2) / (2 * σ ^ 2)) =
      (M : ℝ) ^ (1 - A ^ 2 / 2) := by
    rw [lassoR_sq hn hM]
    have hexp_arg : -((n : ℝ) * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ)))) / (2 * σ ^ 2) =
        -(A ^ 2 / 2) * Real.log (M : ℝ) := by
      have hσne := ne_of_gt hσ; have hnne := ne_of_gt hn0; field_simp
    rw [hexp_arg, Real.rpow_def_of_pos hMpos]
    calc (M : ℝ) * Real.exp (-(A ^ 2 / 2) * Real.log (M : ℝ))
        = Real.exp (Real.log (M : ℝ)) * Real.exp (-(A ^ 2 / 2) * Real.log (M : ℝ)) := by
          rw [Real.exp_log hMpos]
      _ = Real.exp (Real.log (M : ℝ) * (1 - A ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hpow_eq] at h; exact h

-- ============================================================================
-- Part 4: Proof of claim_1 (Lemma B.3)
-- ============================================================================

private lemma dantzig_cone {n M : ℕ} {r : ℝ} {X : Matrix (Fin n) (Fin M) ℝ} {y : Fin n → ℝ}
    {β βD : Fin M → ℝ} (hβ : InDantzigSet X y r β) (hD : IsDantzigSol X y r βD) :
    l1Norm (restrictVec (support β)ᶜ (βD - β)) ≤ l1Norm (restrictVec (support β) (βD - β)) := by
  have hmin : l1Norm βD ≤ l1Norm β := hD.2 β hβ
  have h1 : l1Norm βD = l1Norm (restrictVec (support β) βD) + l1Norm (restrictVec (support β)ᶜ βD) :=
    (l1Norm_restrict_add_compl (support β) βD).symm
  have h2 : l1Norm β = l1Norm (restrictVec (support β) β) := by
    rw [l1Norm_restrict_eq_sum]; unfold l1Norm
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hcompl_eq : l1Norm (restrictVec (support β)ᶜ (βD - β)) = l1Norm (restrictVec (support β)ᶜ βD) := by
    rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_compl, support, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have htri : l1Norm (restrictVec (support β) β) - l1Norm (restrictVec (support β) βD) ≤
      l1Norm (restrictVec (support β) (βD - β)) := by
    rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := abs_sub_abs_le_abs_sub (β j) (βD j)
    rw [abs_sub_comm] at this; exact this
  linarith

private lemma dantzig_dual_det {n M : ℕ}
    (X : Matrix (Fin n) (Fin M) ℝ) (f w : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {βD : Fin M → ℝ} (hD : InDantzigSet X (f + w) r βD)
    (hB : ∀ j : Fin M, |dotProduct (fun i => X i j) w / (n : ℝ)| ≤ r * colNorm X j) :
    linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec βD) / (n : ℝ)) ≤ 2 * r * fMax X := by
  have hfM0 : 0 ≤ fMax X := fMax_nonneg X
  rw [linfNorm_le_iff (by positivity)]
  intro j
  have hDj := hD j
  have hcj : 0 < colNorm X j := hcol j
  have hrew : dotProduct (fun i => X i j) ((f + w) - X.mulVec βD) / ((n : ℝ) * colNorm X j) =
      (dotProduct (fun i => X i j) ((f + w) - X.mulVec βD) / (n : ℝ)) / colNorm X j := by rw [div_div]
  rw [hrew, abs_div, abs_of_pos hcj, div_le_iff₀ hcj] at hDj
  have hsplit : dotProduct (fun i => X i j) (f - X.mulVec βD) / (n : ℝ) =
      dotProduct (fun i => X i j) ((f + w) - X.mulVec βD) / (n : ℝ) -
      dotProduct (fun i => X i j) w / (n : ℝ) := by
    have : f - X.mulVec βD = ((f + w) - X.mulVec βD) - w := by ext i; simp; ring
    rw [this, dotProduct_sub, sub_div]
  rw [hsplit]
  calc _ ≤ |dotProduct (fun i => X i j) ((f + w) - X.mulVec βD) / (n : ℝ)| +
          |dotProduct (fun i => X i j) w / (n : ℝ)| := abs_sub _ _
    _ ≤ r * colNorm X j + r * colNorm X j := add_le_add hDj (hB j)
    _ = 2 * r * colNorm X j := by ring
    _ ≤ 2 * r * fMax X := mul_le_mul_of_nonneg_left (colNorm_le_fMax X j) (by positivity)

theorem prove_claim_1 : claim_1 := by
  refine ⟨fun n M r X y β βD _ _ _ _ hβ hD => dantzig_cone hβ hD, ?_⟩
  intro Ω _ μ _ n M σ A X f W βD hn hM hσ hA hcol hW hD
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hev := prob_eventB μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  exact dantzig_dual_det X f (fun i => W i ω) hr hcol (hD ω).1 hω

end Audit.A7513
