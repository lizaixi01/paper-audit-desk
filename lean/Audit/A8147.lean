import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8147

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Classical

private lemma cont_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contOn_sum {α ι : Type*} [TopologicalSpace α] {u : Set α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun a => ∑ i ∈ s, f i a) u := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma meas_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) : Measurable (fun a => ∑ i ∈ s, f i a) :=
  Finset.measurable_sum s hf

private lemma mem_nhdsWithin_Ici_of_Ioi {t : ℝ} {s : Set ℝ}
    (h0 : t ∈ s) (hi : s ∈ nhdsWithin t (Set.Ioi t)) : s ∈ nhdsWithin t (Set.Ici t) := by
  have heq : Set.Ici t = {t} ∪ Set.Ioi t := by ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [heq, nhdsWithin_union, nhdsWithin_singleton]
  exact Filter.mem_sup.mpr ⟨h0, hi⟩

private lemma real_not_countable_Ioo {a b : ℝ} (h : a < b) : ¬ (Set.Ioo a b).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real h, not_le]
  exact Cardinal.aleph0_lt_continuum

private lemma hd_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {u : Set ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) u t) :
    HasDerivWithinAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) u t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t u (0 : ℝ)
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma measureReal_union4_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A B C D : Set Ω) :
    μ.real (A ∪ B ∪ C ∪ D) ≤ μ.real A + μ.real B + μ.real C + μ.real D := by
  have h1 := measureReal_union_le (μ := μ) (A ∪ B ∪ C) D
  have h2 := measureReal_union_le (μ := μ) (A ∪ B) C
  have h3 := measureReal_union_le (μ := μ) A B
  linarith

private lemma measureReal_union5_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A B C D E : Set Ω) :
    μ.real (A ∪ B ∪ C ∪ D ∪ E) ≤ μ.real A + μ.real B + μ.real C + μ.real D + μ.real E := by
  have h1 := measureReal_union_le (μ := μ) (A ∪ B ∪ C ∪ D) E
  have h2 := measureReal_union4_le (μ := μ) A B C D
  linarith

private lemma pow_le_pow_of_ge_one {a : ℝ} (ha : 1 ≤ a) {i j : ℕ} (hij : i ≤ j) :
    a ^ i ≤ a ^ j := pow_le_pow_right₀ ha hij

private lemma pow_le_pow_of_le_one_nn {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {i j : ℕ} (hij : i ≤ j) :
    a ^ j ≤ a ^ i := pow_le_pow_of_le_one ha0 ha1 hij

-- Core Euclidean vector and ReLU neural network definitions

noncomputable def vecDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, x k * y k

noncomputable def vecNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (x k) ^ 2

noncomputable def vecNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecNormSq x)

def relu (z : ℝ) : ℝ := max z 0

noncomputable def reluInd (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

noncomputable def nnPred {d m : ℕ} (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a r * relu (vecDot (W r) x)

noncomputable def lossVal {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (nnPred W a (x i) - y i) ^ 2

noncomputable def gradW {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) : Fin d → ℝ :=
  fun k => (Real.sqrt (m : ℝ))⁻¹ *
    ∑ i : Fin n, (nnPred W a (x i) - y i) * a r * x i k * reluInd (vecDot (W r) (x i))

noncomputable def gradA {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (r : Fin m) : ℝ :=
  (Real.sqrt (m : ℝ))⁻¹ * ∑ i : Fin n, (nnPred W a (x i) - y i) * relu (vecDot (W r) (x i))

-- Random weight distributions: w_r ~ N(0, I_d), a_r ~ Unif{-1, 1}, i.i.d.

noncomputable def stdGauss (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

private lemma stdGauss_real_ac_volume : (volume : Measure ℝ) ≪ gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have hmeas : AEMeasurable (gaussianPDF 0 1) volume :=
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
  have hae := (withDensity_apply_eq_zero' hmeas).mp h0
  have heq : { x : ℝ | gaussianPDF 0 1 x ≠ 0 } = Set.univ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, gaussianPDF]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 x one_ne_zero))
  rwa [heq, Set.univ_inter] at hae

private lemma prod_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β} [SigmaFinite μ₂] [SigmaFinite ν₂]
    (h1 : μ₁ ≪ ν₁) (h2 : μ₂ ≪ ν₂) : μ₁.prod μ₂ ≪ ν₁.prod ν₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.prod_apply hs] at h0 ⊢
  have hae : ∀ᵐ x ∂ν₁, ν₂ (Prod.mk x ⁻¹' s) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)).mp h0
  have hae1 : ∀ᵐ x ∂μ₁, μ₂ (Prod.mk x ⁻¹' s) = 0 := by
    filter_upwards [h1 hae] with x hx
    exact h2 hx
  exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)).mpr hae1

private lemma volume_ac_stdGauss : ∀ d : ℕ, (volume : Measure (Fin d → ℝ)) ≪ stdGauss d
  | 0 => Measure.AbsolutelyContinuous.mk fun s _ h0 => by
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have huniv : s = Set.univ := Set.eq_univ_of_forall fun y => by rwa [Subsingleton.elim y x]
      rw [huniv] at h0
      have h1 : stdGauss 0 Set.univ = 1 := by unfold stdGauss; exact measure_univ
      exact absurd (h1.symm.trans h0) one_ne_zero
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  | d + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hvol : Measure.map e (volume : Measure (Fin (d + 1) → ℝ)) =
        (volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ)) :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).map_eq
    have hgs : Measure.map e (stdGauss (d + 1)) =
        (gaussianReal 0 1).prod (stdGauss d) := by
      unfold stdGauss
      exact (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussianReal 0 1) 0).map_eq
    haveI : SigmaFinite (stdGauss d) := by unfold stdGauss; infer_instance
    have hac := prod_ac stdGauss_real_ac_volume (volume_ac_stdGauss d)
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have hes : MeasurableSet (e.symm ⁻¹' s) := e.symm.measurable hs
    have hm0 : ((gaussianReal 0 1).prod (stdGauss d)) (e.symm ⁻¹' s) = 0 := by
      rw [← hgs, Measure.map_apply e.measurable hes]
      have : e ⁻¹' (e.symm ⁻¹' s) = s := by ext x; simp
      rwa [this]
    have hv0 := hac hm0
    rw [← hvol, Measure.map_apply e.measurable hes] at hv0
    have : e ⁻¹' (e.symm ⁻¹' s) = s := by ext x; simp
    rwa [this] at hv0


noncomputable def wInitLaw (m d : ℕ) : Measure (Fin m → Fin d → ℝ) :=
  Measure.pi (fun _ : Fin m => stdGauss d)

noncomputable def rademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

noncomputable def aInitLaw (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => rademacherLaw)

noncomputable def initLaw (m d : ℕ) : Measure ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
  (wInitLaw m d).prod (aInitLaw m)

-- Gram matrices, operator norm, and minimum eigenvalue

noncomputable def gramInf {n d : ℕ} (x : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ w, vecDot (x i) (x j) *
    (if 0 ≤ vecDot w (x i) ∧ 0 ≤ vecDot w (x j) then (1 : ℝ) else 0) ∂(stdGauss d)

noncomputable def gramMat {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W : Fin m → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (m : ℝ)⁻¹ * vecDot (x i) (x j) *
    ∑ r : Fin m, if 0 ≤ vecDot (W r) (x i) ∧ 0 ≤ vecDot (W r) (x j) then (1 : ℝ) else 0

noncomputable def gramMatJoint {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (m : ℝ)⁻¹ * vecDot (x i) (x j) *
    ∑ r : Fin m, (a r) ^ 2 *
      (if 0 ≤ vecDot (W r) (x i) ∧ 0 ≤ vecDot (W r) (x j) then (1 : ℝ) else 0)

noncomputable def matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = vecNorm (A.mulVec v) }

noncomputable def minEig {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = dotProduct v (H.mulVec v) }

-- Gradient flow trajectories and discrete gradient descent iterates

def IsGFTrans {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (W0 : Fin m → Fin d → ℝ) (W : ℝ → Fin m → Fin d → ℝ) : Prop :=
  W 0 = W0 ∧
  ∀ t : ℝ, 0 ≤ t → ∀ r : Fin m,
    HasDerivWithinAt (fun s => W s r) (fun k => -gradW x y a (W t) r k) (Set.Ici 0) t

def IsGFJointTrans {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W0 : Fin m → Fin d → ℝ) (a0 : Fin m → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) : Prop :=
  W 0 = W0 ∧ a 0 = a0 ∧
  ∀ t : ℝ, 0 ≤ t → ∀ r : Fin m,
    HasDerivWithinAt (fun s => W s r) (fun k => -gradW x y (a t) (W t) r k) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s => a s r) (-gradA x y (W t) (a t) r) (Set.Ici 0) t

noncomputable def gdStep {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (η : ℝ) (W : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  fun r k => W r k - η * gradW x y a W r k

noncomputable def gdIter {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (η : ℝ) (W0 : Fin m → Fin d → ℝ) : ℕ → Fin m → Fin d → ℝ
  | 0 => W0
  | k + 1 => gdStep x y a η (gdIter x y a η W0 k)

-- Perturbation events and radii used in Sections 4 and A.1

def flipEvent {d m : ℕ} (x : Fin d → ℝ) (W0 : Fin m → Fin d → ℝ) (R : ℝ) (r : Fin m) : Prop :=
  ∃ w : Fin d → ℝ, vecNorm (fun k => w k - W0 r k) ≤ R ∧
    ((0 ≤ vecDot x (W0 r)) ≠ (0 ≤ vecDot x w))

noncomputable def badSet {n d m : ℕ} (x : Fin n → Fin d → ℝ) (W0 : Fin m → Fin d → ℝ)
    (R : ℝ) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun r => flipEvent (x i) W0 R r)

noncomputable def jointRw (n : ℕ) (lam0 δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * lam0 * δ / (32 * (n : ℝ) ^ 2)

noncomputable def jointRa (n : ℕ) (lam0 : ℝ) : ℝ :=
  lam0 / (16 * (n : ℝ) ^ 2)

noncomputable def jointRwPrime (n m : ℕ) (lam0 : ℝ) (y u0 : Fin n → ℝ) : ℝ :=
  4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) / (Real.sqrt (m : ℝ) * lam0)

noncomputable def jointRaPrime (n m : ℕ) (lam0 δ : ℝ) (y u0 : Fin n → ℝ) : ℝ :=
  8 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) *
    Real.sqrt (Real.log ((m * n : ℝ) / δ)) / (Real.sqrt (m : ℝ) * lam0)

-- ============================================================================
-- Statements of all 16 numbered Theorems, Lemmas, and Corollaries
-- ============================================================================

-- Theorem 3.1 (thm:least_eigen): non-parallel inputs imply strictly positive minEig(H^inf)
def claim_1 : Prop :=
  ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ),
    0 < n → 0 < d →
    (∀ i : Fin n, x i ≠ 0) →
    (∀ i j : Fin n, i ≠ j → ∀ c : ℝ, x i ≠ c • x j) →
    0 < minEig (gramInf x)

-- Theorem 3.2 (thm:main_gf, MAIN): linear convergence of gradient flow (first layer trained)
def claim_2 : Prop :=
  ∀ C : ℝ, 0 ≤ C →
  ∃ c : ℝ, 0 < c ∧
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ i : Fin n, |y i| ≤ C) →
    0 < minEig (gramInf x) →
    (m : ℝ) ≥ c * (n : ℝ) ^ 6 / ((minEig (gramInf x)) ^ 4 * δ ^ 3) →
    (initLaw m d).real { p | ∀ W : ℝ → Fin m → Fin d → ℝ,
      IsGFTrans x y p.2 p.1 W →
      ∀ t : ℝ, 0 ≤ t →
        vecNormSq (fun i => nnPred (W t) p.2 (x i) - y i) ≤
          Real.exp (-(minEig (gramInf x)) * t) *
            vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) } ≥ 1 - δ

-- Lemma 3.1 (lem:H0_close_Hinft): concentration of H(0) around H^inf
def claim_3 : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    0 < minEig (gramInf x) →
    (m : ℝ) ≥ c * ((n : ℝ) ^ 2 / (minEig (gramInf x)) ^ 2) * Real.log ((n : ℝ) / δ) →
    (wInitLaw m d).real { W0 |
      matOpNorm (gramMat x W0 - gramInf x) ≤ minEig (gramInf x) / 4 ∧
      minEig (gramMat x W0) ≥ 3 * minEig (gramInf x) / 4 } ≥ 1 - δ

-- Lemma 3.2 (lem:close_to_init_small_perturbation): stability of H(W) under small weight perturbations
def claim_4 : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    0 < minEig (gramInf x) →
    let R := c * δ * minEig (gramInf x) / (n : ℝ) ^ 2
    (wInitLaw m d).real { W0 |
      ∀ W' : Fin m → Fin d → ℝ,
        (∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ R) →
        matOpNorm (gramMat x W' - gramMat x W0) < minEig (gramInf x) / 4 ∧
        (minEig (gramMat x W0) ≥ 3 * minEig (gramInf x) / 4 →
          minEig (gramMat x W') > minEig (gramInf x) / 2) } ≥ 1 - δ

-- Lemma 3.3 (lem:small_perturbation_close_to_init): AS PRINTED with R' = sqrt(n)*||y-u(0)||/(sqrt(m)*lam0)
-- Missing factor of 2 (lines 141, 165, 168 drop /2 inside exp(-lam0*s/2)); refuted below
def claim_5 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (W0 : Fin m → Fin d → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (t : ℝ),
    0 < n → 0 < d → 0 < m → 0 ≤ t →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ r : Fin m, a r = -1 ∨ a r = 1) →
    0 < minEig (gramInf x) →
    IsGFTrans x y a W0 W →
    (∀ s : ℝ, 0 ≤ s → s ≤ t → minEig (gramMat x (W s)) ≥ minEig (gramInf x) / 2) →
    vecNormSq (fun i => y i - nnPred (W t) a (x i)) ≤
      Real.exp (-(minEig (gramInf x)) * t) * vecNormSq (fun i => y i - nnPred W0 a (x i)) ∧
    ∀ r : Fin m, vecNorm (fun k => W t r k - W0 r k) ≤
      Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) /
        (Real.sqrt (m : ℝ) * minEig (gramInf x))

-- Lemma 3.4 (lem:main): AS PRINTED using R' from Lemma 3.3 (missing factor of 2); refuted below
def claim_6 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (W0 : Fin m → Fin d → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (R : ℝ),
    0 < n → 0 < d → 0 < m → 0 < R →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ r : Fin m, a r = -1 ∨ a r = 1) →
    0 < minEig (gramInf x) →
    matOpNorm (gramMat x W0 - gramInf x) ≤ minEig (gramInf x) / 4 →
    minEig (gramMat x W0) ≥ 3 * minEig (gramInf x) / 4 →
    (∀ W' : Fin m → Fin d → ℝ,
      (∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ R) →
      matOpNorm (gramMat x W' - gramMat x W0) < minEig (gramInf x) / 4 ∧
      minEig (gramMat x W') > minEig (gramInf x) / 2) →
    IsGFTrans x y a W0 W →
    let R' := Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) /
      (Real.sqrt (m : ℝ) * minEig (gramInf x))
    R' < R →
    ∀ t : ℝ, 0 ≤ t →
      minEig (gramMat x (W t)) ≥ minEig (gramInf x) / 2 ∧
      (∀ r : Fin m, vecNorm (fun k => W t r k - W0 r k) ≤ R') ∧
      vecNormSq (fun i => y i - nnPred (W t) a (x i)) ≤
        Real.exp (-(minEig (gramInf x)) * t) * vecNormSq (fun i => y i - nnPred W0 a (x i))

-- Theorem 3.3 (thm:main_gf_joint, MAIN): linear convergence of gradient flow training both layers
def claim_7 : Prop :=
  ∀ C : ℝ, 0 ≤ C →
  ∃ c : ℝ, 0 < c ∧
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ i : Fin n, |y i| ≤ C) →
    0 < minEig (gramInf x) →
    (m : ℝ) ≥ c * (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / ((minEig (gramInf x)) ^ 4 * δ ^ 3) →
    (initLaw m d).real { p | ∀ (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ),
      IsGFJointTrans x y p.1 p.2 W a →
      ∀ t : ℝ, 0 ≤ t →
        vecNormSq (fun i => nnPred (W t) (a t) (x i) - y i) ≤
          Real.exp (-(minEig (gramInf x)) * t) *
            vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) } ≥ 1 - δ

-- Theorem 4.1 (thm:main_gd, MAIN): linear convergence of discrete gradient descent
def claim_8 : Prop :=
  ∀ C : ℝ, 0 ≤ C →
  ∃ c cη : ℝ, 0 < c ∧ 0 < cη ∧
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (δ η : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    0 < η → η ≤ cη * minEig (gramInf x) / (n : ℝ) ^ 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ i : Fin n, |y i| ≤ C) →
    0 < minEig (gramInf x) →
    (m : ℝ) ≥ c * (n : ℝ) ^ 6 / ((minEig (gramInf x)) ^ 4 * δ ^ 3) →
    (initLaw m d).real { p | ∀ k : ℕ,
      vecNormSq (fun i => nnPred (gdIter x y p.2 η p.1 k) p.2 (x i) - y i) ≤
        (1 - η * minEig (gramInf x) / 2) ^ k *
          vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) } ≥ 1 - δ

-- Corollary 4.1 (cor:dist_from_init): weight deviation bound under linear convergence up to step k
def claim_9 : Prop :=
  ∀ (n d m k : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (W0 : Fin m → Fin d → ℝ) (η : ℝ),
    0 < n → 0 < d → 0 < m → 0 < η →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ r : Fin m, a r = -1 ∨ a r = 1) →
    0 < minEig (gramInf x) →
    η * minEig (gramInf x) / 2 ≤ 1 →
    (∀ k' : ℕ, k' ≤ k →
      vecNormSq (fun i => y i - nnPred (gdIter x y a η W0 k') a (x i)) ≤
        (1 - η * minEig (gramInf x) / 2) ^ k' *
          vecNormSq (fun i => y i - nnPred W0 a (x i))) →
    ∀ r : Fin m,
      vecNorm (fun j => gdIter x y a η W0 (k + 1) r j - W0 r j) ≤
        4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) /
          (Real.sqrt (m : ℝ) * minEig (gramInf x))

-- Lemma 4.1 (lem:bounds_Si_perp): high-probability bound on sum of |S_i^perp|
def claim_10 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (R δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 ≤ R → 0 < δ → δ ≤ 1 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (wInitLaw m d).real { W0 |
      (∑ i : Fin n, ((badSet x W0 R i).card : ℝ)) ≤ C * (m : ℝ) * (n : ℝ) * R / δ } ≥ 1 - δ

-- Lemma A.1 (lem:no_overlap): hyperplane D_i not covered by union of D_j for j != i
def claim_11 : Prop :=
  ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ),
    0 < n → 0 < d →
    (∀ i j : Fin n, i ≠ j → ∀ c : ℝ, x i ≠ c • x j) →
    ∀ i : Fin n,
      ¬ ({ w : Fin d → ℝ | vecDot w (x i) = 0 } ⊆
          ⋃ (j : Fin n) (_ : j ≠ i), { w : Fin d → ℝ | vecDot w (x j) = 0 })

-- Lemma A.2 (lem:joint_linear_converge): linear loss decay when minEig(H(s)) >= lam0/2 on [0, t]
def claim_12 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W0 : Fin m → Fin d → ℝ) (a0 : Fin m → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) (t : ℝ),
    0 < n → 0 < d → 0 < m → 0 ≤ t →
    0 < minEig (gramInf x) →
    IsGFJointTrans x y W0 a0 W a →
    (∀ s : ℝ, 0 ≤ s → s ≤ t → minEig (gramMatJoint x (W s) (a s)) ≥ minEig (gramInf x) / 2) →
    vecNormSq (fun i => y i - nnPred (W t) (a t) (x i)) ≤
      Real.exp (-(minEig (gramInf x)) * t) * vecNormSq (fun i => y i - nnPred W0 a0 (x i))

-- Lemma A.3 (lem:joint_close_to_init_small_perb): stability of joint Gram matrix under (R_w, R_a)
def claim_13 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    0 < minEig (gramInf x) →
    let lam0 := minEig (gramInf x)
    (initLaw m d).real { p |
      ∀ (W' : Fin m → Fin d → ℝ) (a' : Fin m → ℝ),
        (∀ r : Fin m, vecNorm (fun k => W' r k - p.1 r k) ≤ jointRw n lam0 δ) →
        (∀ r : Fin m, |a' r - p.2 r| ≤ jointRa n lam0) →
        matOpNorm (gramMatJoint x W' a' - gramMatJoint x p.1 p.2) ≤ lam0 / 4 ∧
        (minEig (gramMatJoint x p.1 p.2) ≥ 3 * lam0 / 4 →
          minEig (gramMatJoint x W' a') > lam0 / 2) } ≥ 1 - δ

-- Lemma A.4 (lem:perturb_w): weight drift bound in joint training
def claim_14 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W0 : Fin m → Fin d → ℝ) (a0 : Fin m → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) (t : ℝ),
    0 < n → 0 < d → 0 < m → 0 ≤ t →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ r : Fin m, a0 r = -1 ∨ a0 r = 1) →
    0 < minEig (gramInf x) →
    IsGFJointTrans x y W0 a0 W a →
    let lam0 := minEig (gramInf x)
    (∀ s : ℝ, 0 ≤ s → s ≤ t → minEig (gramMatJoint x (W s) (a s)) ≥ lam0 / 2) →
    (∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ r : Fin m, |a s r - a0 r| ≤ jointRa n lam0) →
    ∀ r : Fin m,
      vecNorm (fun k => W t r k - W0 r k) ≤
        jointRwPrime n m lam0 y (fun i => nnPred W0 a0 (x i))

-- Lemma A.5 (lem:perturb_a): output-layer drift bound in joint training
def claim_15 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    0 < minEig (gramInf x) →
    let lam0 := minEig (gramInf x)
    (wInitLaw m d).real { W0 |
      ∀ (y : Fin n → ℝ) (a0 : Fin m → ℝ)
        (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) (t : ℝ),
        0 ≤ t →
        (∀ r : Fin m, a0 r = -1 ∨ a0 r = 1) →
        IsGFJointTrans x y W0 a0 W a →
        (∀ s : ℝ, 0 ≤ s → s ≤ t → minEig (gramMatJoint x (W s) (a s)) ≥ lam0 / 2) →
        (∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ r : Fin m,
          vecNorm (fun k => W s r k - W0 r k) ≤ jointRw n lam0 δ) →
        ∀ r : Fin m,
          |a t r - a0 r| ≤ jointRaPrime n m lam0 δ y (fun i => nnPred W0 a0 (x i)) } ≥ 1 - δ

-- Lemma A.6 (lem:joint_continuous_induction): bootstrap induction for joint gradient flow
def claim_16 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W0 : Fin m → Fin d → ℝ) (a0 : Fin m → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ r : Fin m, a0 r = -1 ∨ a0 r = 1) →
    0 < minEig (gramInf x) →
    let lam0 := minEig (gramInf x)
    let u0 := fun i => nnPred W0 a0 (x i)
    minEig (gramMatJoint x W0 a0) ≥ 3 * lam0 / 4 →
    (∀ (W' : Fin m → Fin d → ℝ) (a' : Fin m → ℝ),
      (∀ r : Fin m, vecNorm (fun k => W' r k - W0 r k) ≤ jointRw n lam0 δ) →
      (∀ r : Fin m, |a' r - a0 r| ≤ jointRa n lam0) →
      matOpNorm (gramMatJoint x W' a' - gramMatJoint x W0 a0) ≤ lam0 / 4 ∧
      minEig (gramMatJoint x W' a') > lam0 / 2) →
    (∀ i : Fin n, ∀ r : Fin m,
      |vecDot (W0 r) (x i)| ≤ 3 * Real.sqrt (Real.log ((m * n : ℝ) / δ))) →
    IsGFJointTrans x y W0 a0 W a →
    jointRwPrime n m lam0 y u0 < jointRw n lam0 δ →
    jointRaPrime n m lam0 δ y u0 < jointRa n lam0 →
    ∀ t : ℝ, 0 ≤ t →
      minEig (gramMatJoint x (W t) (a t)) ≥ lam0 / 2 ∧
      (∀ r : Fin m, vecNorm (fun k => W t r k - W0 r k) ≤ jointRwPrime n m lam0 y u0) ∧
      (∀ r : Fin m, |a t r - a0 r| ≤ jointRaPrime n m lam0 δ y u0) ∧
      vecNormSq (fun i => y i - nnPred (W t) (a t) (x i)) ≤
        Real.exp (-lam0 * t) * vecNormSq (fun i => y i - u0 i)

-- ============================================================================
-- Helper lemmas: linear algebra, norms, eigenvalues, and Gram matrices
-- ============================================================================

private lemma vecDot_comm {d : ℕ} (x y : Fin d → ℝ) : vecDot x y = vecDot y x := by
  unfold vecDot
  exact Finset.sum_congr rfl fun k _ => mul_comm (x k) (y k)

private lemma vecDot_self {d : ℕ} (x : Fin d → ℝ) : vecDot x x = vecNormSq x := by
  unfold vecDot vecNormSq
  exact Finset.sum_congr rfl fun k _ => (sq (x k)).symm

private lemma vecNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun k _ => sq_nonneg (x k)

private lemma vecNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

private lemma vecNorm_sq {d : ℕ} (x : Fin d → ℝ) : (vecNorm x) ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

private lemma vecDot_sub_left {d : ℕ} (x y z : Fin d → ℝ) :
    vecDot (fun k => x k - y k) z = vecDot x z - vecDot y z := by
  unfold vecDot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => sub_mul (x k) (y k) (z k)

private lemma vecDot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    vecDot (fun k => x k + y k) z = vecDot x z + vecDot y z := by
  unfold vecDot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => add_mul (x k) (y k) (z k)

private lemma vecDot_sq_le {d : ℕ} (x y : Fin d → ℝ) :
    (vecDot x y) ^ 2 ≤ vecNormSq x * vecNormSq y := by
  unfold vecDot vecNormSq
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private lemma abs_vecDot_le {d : ℕ} (x y : Fin d → ℝ) :
    |vecDot x y| ≤ vecNorm x * vecNorm y := by
  have hsq : (vecDot x y) ^ 2 ≤ (vecNorm x * vecNorm y) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]
    exact vecDot_sq_le x y
  have hnn : 0 ≤ vecNorm x * vecNorm y := mul_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y)
  exact abs_le.mpr (abs_le_of_sq_le_sq hsq hnn |> abs_le.mp)

private lemma vecNormSq_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    vecNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext k
    have hk : (x k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hk
  · intro h
    subst h
    simp [vecNormSq]

private lemma vecNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    vecNorm x = 0 ↔ x = 0 := by
  unfold vecNorm
  rw [Real.sqrt_eq_zero (vecNormSq_nonneg x), vecNormSq_eq_zero_iff]

private lemma vecNormSq_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    vecNormSq (fun k => c * x k) = c ^ 2 * vecNormSq x := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma vecNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    vecNorm (fun k => c * x k) = |c| * vecNorm x := by
  unfold vecNorm
  rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma vecNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    vecNorm (fun k => x k + y k) ≤ vecNorm x + vecNorm y := by
  have h1 : vecNormSq (fun k => x k + y k) ≤ (vecNorm x + vecNorm y) ^ 2 := by
    have hexp : vecNormSq (fun k => x k + y k) =
        vecNormSq x + 2 * vecDot x y + vecNormSq y := by
      unfold vecNormSq vecDot
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexp]
    have hcs : vecDot x y ≤ vecNorm x * vecNorm y := (le_abs_self _).trans (abs_vecDot_le x y)
    nlinarith [vecNorm_sq x, vecNorm_sq y]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y), h1⟩

private lemma vecNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ) :
    vecNorm (fun k => ∑ i ∈ s, f i k) ≤ ∑ i ∈ s, vecNorm (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [vecNorm, vecNormSq]
  | insert a s ha ih =>
    have heq : (fun k => ∑ i ∈ insert a s, f i k) =
        fun k => f a k + ∑ i ∈ s, f i k := by
      funext k
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (vecNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma vecNorm_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    vecNorm (fun k => x k - y k) ≤ vecNorm x + vecNorm y := by
  have heq : (fun k => x k - y k) = fun k => x k + (-1) * y k := by funext k; ring
  rw [heq]
  have h := vecNorm_add_le x (fun k => (-1) * y k)
  rw [vecNorm_smul] at h
  simpa using h

private lemma vecNorm_sub_triangle {d : ℕ} (x y z : Fin d → ℝ) :
    vecNorm (fun k => x k - z k) ≤
      vecNorm (fun k => x k - y k) + vecNorm (fun k => y k - z k) := by
  have heq : (fun k => x k - z k) = fun k => (x k - y k) + (y k - z k) := by funext k; ring
  rw [heq]
  exact vecNorm_add_le _ _

private lemma sum_abs_le_sqrt_mul_vecNorm {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, |v i| ≤ Real.sqrt (n : ℝ) * vecNorm v := by
  have hsq : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * vecNormSq v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => |v i|)
    simpa [vecNormSq] using h
  have hnn : 0 ≤ Real.sqrt (n : ℝ) * vecNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)
  have hsq2 : (Real.sqrt (n : ℝ) * vecNorm v) ^ 2 = (n : ℝ) * vecNormSq v := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), vecNorm_sq]
  nlinarith [sq_nonneg (∑ i : Fin n, |v i| - Real.sqrt (n : ℝ) * vecNorm v),
    Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (v i))]

private lemma relu_sub_abs_le (a b : ℝ) : |relu a - relu b| ≤ |a - b| := by
  unfold relu
  rw [abs_le]
  constructor
  · have h1 := le_max_right b 0
    have h2 := le_max_left a 0
    have h3 := le_max_right a 0
    cases le_total b 0 with
    | inl hb =>
      rw [max_eq_right hb]
      linarith [abs_nonneg (a - b)]
    | inr hb =>
      rw [max_eq_left hb]
      linarith [neg_abs_le (a - b)]
  · cases le_total a 0 with
    | inl ha =>
      rw [max_eq_right ha]
      linarith [le_max_right b 0, abs_nonneg (a - b)]
    | inr ha =>
      rw [max_eq_left ha]
      linarith [le_max_left b 0, le_abs_self (a - b)]

private lemma relu_le_abs (z : ℝ) : 0 ≤ relu z ∧ relu z ≤ |z| := by
  unfold relu
  exact ⟨le_max_right z 0, max_le (le_abs_self z) (abs_nonneg z)⟩

private lemma reluInd_bounds (z : ℝ) : 0 ≤ reluInd z ∧ reluInd z ≤ 1 := by
  unfold reluInd
  split_ifs <;> norm_num

private lemma relu_sq_eq (z : ℝ) : (relu z) ^ 2 = z ^ 2 * reluInd z := by
  unfold relu reluInd
  by_cases h : 0 ≤ z
  · simp [max_eq_left h, h]
  · simp [max_eq_right (le_of_not_ge h), h]

private lemma gradW_vecNorm_le {n d m : ℕ} (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (a : Fin m → ℝ)
    (W : Fin m → Fin d → ℝ) (r : Fin m)
    (hx : ∀ i : Fin n, vecNormSq (x i) = 1) :
    vecNorm (gradW x y a W r) ≤
      |a r| * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W a (x i)) / Real.sqrt (m : ℝ) := by
  have hm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have heq : gradW x y a W r =
      fun k => (Real.sqrt (m : ℝ))⁻¹ *
        ∑ i : Fin n, ((nnPred W a (x i) - y i) * a r * reluInd (vecDot (W r) (x i))) * x i k := by
    funext k
    unfold gradW
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq, vecNorm_smul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hm_pos))]
  have h1 : vecNorm (fun k => ∑ i : Fin n,
      ((nnPred W a (x i) - y i) * a r * reluInd (vecDot (W r) (x i))) * x i k) ≤
      ∑ i : Fin n, |a r| * |y i - nnPred W a (x i)| := by
    calc vecNorm _ ≤ ∑ i : Fin n, vecNorm (fun k =>
          ((nnPred W a (x i) - y i) * a r * reluInd (vecDot (W r) (x i))) * x i k) :=
          vecNorm_sum_le _ _
      _ ≤ ∑ i : Fin n, |a r| * |y i - nnPred W a (x i)| := by
          apply Finset.sum_le_sum
          intro i _
          rw [vecNorm_smul, vecNorm, hx i, Real.sqrt_one, mul_one, abs_mul, abs_mul,
            abs_sub_comm (nnPred W a (x i)) (y i)]
          have hri := reluInd_bounds (vecDot (W r) (x i))
          rw [abs_of_nonneg hri.1]
          have h1 : |a r| * |y i - nnPred W a (x i)| * reluInd (vecDot (W r) (x i)) ≤ |a r| * |y i - nnPred W a (x i)| * 1 := mul_le_mul_of_nonneg_left hri.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)); linarith
  calc (Real.sqrt (m : ℝ))⁻¹ * _ ≤
        (Real.sqrt (m : ℝ))⁻¹ * (∑ i : Fin n, |a r| * |y i - nnPred W a (x i)|) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hm_pos))
    _ = (Real.sqrt (m : ℝ))⁻¹ * (|a r| * ∑ i : Fin n, |y i - nnPred W a (x i)|) := by
        congr 1; exact (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.sqrt (m : ℝ))⁻¹ * (|a r| * (Real.sqrt (n : ℝ) *
          vecNorm (fun i => y i - nnPred W a (x i)))) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hm_pos))
        exact mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_vecNorm _) (abs_nonneg _)
    _ = |a r| * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W a (x i)) /
          Real.sqrt (m : ℝ) := by ring

-- Matrix operator norm and minimum eigenvalue helpers

private lemma matOpNorm_set_bddAbove {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = vecNorm (A.mulVec v) } := by
  refine ⟨Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2), ?_⟩
  rintro q ⟨v, hv, rfl⟩
  have hsq : vecNormSq (A.mulVec v) ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    unfold vecNormSq
    apply Finset.sum_le_sum
    intro i _
    have hcs : (A.mulVec v i) ^ 2 ≤ (∑ j : Fin n, (A i j) ^ 2) * vecNormSq v := by
      unfold Matrix.mulVec dotProduct vecNormSq
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
    rw [hv, mul_one] at hcs
    exact hcs
  exact Real.sqrt_le_sqrt hsq

private lemma matOpNorm_set_nonempty {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = vecNorm (A.mulVec v) }.Nonempty := by
  let e0 : Fin n → ℝ := fun k => if k = ⟨0, hn⟩ then 1 else 0
  refine ⟨vecNorm (A.mulVec e0), e0, ?_, rfl⟩
  unfold vecNormSq
  simp [e0]

private lemma matOpNorm_nonneg {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matOpNorm A := by
  obtain ⟨q, v, hv, rfl⟩ := matOpNorm_set_nonempty hn A
  exact (vecNorm_nonneg _).trans (le_csSup (matOpNorm_set_bddAbove A) ⟨v, hv, rfl⟩)

private lemma matOpNorm_mulVec_le {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    vecNorm (A.mulVec v) ≤ matOpNorm A * vecNorm v := by
  by_cases hv : v = 0
  · subst hv; simp [vecNorm, vecNormSq]
  · have hpos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm (by rwa [ne_eq, vecNorm_eq_zero_iff]))
    let u : Fin n → ℝ := fun k => (vecNorm v)⁻¹ * v k
    have hu : vecNormSq u = 1 := by
      have : vecNormSq u = (vecNorm v)⁻¹ ^ 2 * vecNormSq v := vecNormSq_smul _ _
      rw [this, ← vecNorm_sq v]
      field_simp
    have hmem : vecNorm (A.mulVec u) ≤ matOpNorm A :=
      le_csSup (matOpNorm_set_bddAbove A) ⟨u, hu, rfl⟩
    have hscale : A.mulVec u = fun i => (vecNorm v)⁻¹ * A.mulVec v i := by
      funext i
      unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [u]; ring
    rw [hscale, vecNorm_smul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))] at hmem
    have := mul_le_mul_of_nonneg_right hmem (le_of_lt hpos)
    calc vecNorm (A.mulVec v) = (vecNorm v)⁻¹ * vecNorm (A.mulVec v) * vecNorm v := by field_simp
      _ ≤ matOpNorm A * vecNorm v := this

private lemma matOpNorm_le_frob {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm A ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) := by
  apply csSup_le (matOpNorm_set_nonempty hn A)
  rintro q ⟨v, hv, rfl⟩
  have hsq : vecNormSq (A.mulVec v) ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    unfold vecNormSq
    apply Finset.sum_le_sum
    intro i _
    have hcs : (A.mulVec v i) ^ 2 ≤ (∑ j : Fin n, (A i j) ^ 2) * vecNormSq v := by
      unfold Matrix.mulVec dotProduct vecNormSq
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
    rw [hv, mul_one] at hcs
    exact hcs
  exact Real.sqrt_le_sqrt hsq

private lemma frob_le_sum_abs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  have h1 : ∀ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ (∑ j : Fin n, |A i j|) ^ 2 := fun i => by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |A i j|)
      (fun j _ => abs_nonneg _)
    simpa [sq_abs] using this
  have h2 : ∑ i : Fin n, (∑ j : Fin n, |A i j|) ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin n, |A i j|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  exact (Finset.sum_le_sum fun i _ => h1 i).trans h2

private lemma matOpNorm_le_sum_abs {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm A ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| :=
  (matOpNorm_le_frob hn A).trans (frob_le_sum_abs A)

private lemma matOpNorm_add_le {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  apply csSup_le (matOpNorm_set_nonempty hn (A + B))
  rintro q ⟨v, hv, rfl⟩
  have hvn : vecNorm v = 1 := by unfold vecNorm; rw [hv, Real.sqrt_one]
  have heq : (A + B).mulVec v = fun i => A.mulVec v i + B.mulVec v i := by
    funext i; exact congrFun (Matrix.add_mulVec A B v) i
  rw [heq]
  calc vecNorm (fun i => A.mulVec v i + B.mulVec v i)
      ≤ vecNorm (A.mulVec v) + vecNorm (B.mulVec v) := vecNorm_add_le _ _
    _ ≤ matOpNorm A * vecNorm v + matOpNorm B * vecNorm v :=
        add_le_add (matOpNorm_mulVec_le hn A v) (matOpNorm_mulVec_le hn B v)
    _ = matOpNorm A + matOpNorm B := by rw [hvn]; ring

private lemma abs_quad_le_matOpNorm {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    |dotProduct v (A.mulVec v)| ≤ matOpNorm A * vecNormSq v := by
  have hd : dotProduct v (A.mulVec v) = vecDot v (A.mulVec v) := rfl
  rw [hd]
  calc |vecDot v (A.mulVec v)|
      ≤ vecNorm v * vecNorm (A.mulVec v) := abs_vecDot_le _ _
    _ ≤ vecNorm v * (matOpNorm A * vecNorm v) :=
        mul_le_mul_of_nonneg_left (matOpNorm_mulVec_le hn A v) (vecNorm_nonneg v)
    _ = matOpNorm A * (vecNorm v) ^ 2 := by ring
    _ = matOpNorm A * vecNormSq v := by rw [vecNorm_sq]

private lemma minEig_set_bddBelow {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = dotProduct v (H.mulVec v) } := by
  refine ⟨-matOpNorm H, ?_⟩
  rintro q ⟨v, hv, rfl⟩
  have h := abs_quad_le_matOpNorm hn H v
  rw [hv, mul_one] at h
  exact (abs_le.mp h).1

private lemma minEig_set_nonempty {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) :
    { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = dotProduct v (H.mulVec v) }.Nonempty := by
  let e0 : Fin n → ℝ := fun k => if k = ⟨0, hn⟩ then 1 else 0
  refine ⟨dotProduct e0 (H.mulVec e0), e0, ?_, rfl⟩
  unfold vecNormSq; simp [e0]

private lemma minEig_ge_iff {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    lam ≤ minEig H ↔ ∀ v : Fin n → ℝ, lam * vecNormSq v ≤ dotProduct v (H.mulVec v) := by
  constructor
  · intro h v
    by_cases hv : v = 0
    · subst hv; simp [vecNormSq]
    · have hpos : 0 < vecNorm v :=
        lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm (by rwa [ne_eq, vecNorm_eq_zero_iff]))
      let u : Fin n → ℝ := fun k => (vecNorm v)⁻¹ * v k
      have hu : vecNormSq u = 1 := by
        rw [vecNormSq_smul, ← vecNorm_sq v]; field_simp
      have hle : lam ≤ dotProduct u (H.mulVec u) :=
        h.trans (csInf_le (minEig_set_bddBelow hn H) ⟨u, hu, rfl⟩)
      have hquad : dotProduct u (H.mulVec u) = (vecNormSq v)⁻¹ * dotProduct v (H.mulVec v) := by
        have hvsq : (vecNorm v) ^ 2 = vecNormSq v := vecNorm_sq v
        have hstep : ∀ i : Fin n, u i * H.mulVec u i = (vecNormSq v)⁻¹ * (v i * H.mulVec v i) := fun i => by
          have hm1 : H.mulVec u i = (vecNorm v)⁻¹ * H.mulVec v i := by
            change ∑ j : Fin n, H i j * ((vecNorm v)⁻¹ * v j) = (vecNorm v)⁻¹ * ∑ j : Fin n, H i j * v j
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          rw [hm1]; simp only [u]; rw [← hvsq]; field_simp
        change ∑ i : Fin n, u i * H.mulVec u i = (vecNormSq v)⁻¹ * ∑ i : Fin n, v i * H.mulVec v i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hstep i
      rw [hquad] at hle
      have hsq_pos : 0 < vecNormSq v := by rw [← vecNorm_sq v]; positivity
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hsq_pos)
      calc lam * vecNormSq v = vecNormSq v * lam := mul_comm _ _
        _ ≤ vecNormSq v * ((vecNormSq v)⁻¹ * dotProduct v (H.mulVec v)) := this
        _ = dotProduct v (H.mulVec v) := by field_simp
  · intro h
    apply le_csInf (minEig_set_nonempty hn H)
    rintro q ⟨v, hv, rfl⟩
    have := h v
    rwa [hv, mul_one] at this

private lemma minEig_le_diag {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    minEig H ≤ H i i := by
  let ei : Fin n → ℝ := fun k => if k = i then 1 else 0
  have hei : vecNormSq ei = 1 := by unfold vecNormSq; simp [ei]
  have h := csInf_le (minEig_set_bddBelow hn H) ⟨ei, hei, rfl⟩
  have hq : dotProduct ei (H.mulVec ei) = H i i := by
    simp [dotProduct, Matrix.mulVec, ei]
  rwa [hq] at h

private lemma minEig_sub_ge {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℝ) :
    minEig A - matOpNorm (B - A) ≤ minEig B := by
  rw [minEig_ge_iff hn]
  intro v
  have hA : minEig A * vecNormSq v ≤ dotProduct v (A.mulVec v) :=
    (minEig_ge_iff hn A (minEig A)).mp le_rfl v
  have hdiff : |dotProduct v ((B - A).mulVec v)| ≤ matOpNorm (B - A) * vecNormSq v :=
    abs_quad_le_matOpNorm hn (B - A) v
  have hsub : dotProduct v ((B - A).mulVec v) =
      dotProduct v (B.mulVec v) - dotProduct v (A.mulVec v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have hl : -(matOpNorm (B - A) * vecNormSq v) ≤
      dotProduct v (B.mulVec v) - dotProduct v (A.mulVec v) := by
    rw [← hsub]; exact (abs_le.mp hdiff).1
  linarith

private lemma minEig_pos_of_posDef {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)) :
    0 < minEig H := by
  let S : Set (Fin n → ℝ) := { v | vecNormSq v = 1 }
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S := isClosed_eq (by
      unfold vecNormSq
      exact cont_sum Finset.univ fun k _ => (continuous_apply k).pow 2) continuous_const
    have hbdd : Bornology.IsBounded S := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, fun v hv => ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr fun k => ?_
      have hk : (v k) ^ 2 ≤ 1 := by
        have hv1 : vecNormSq v = 1 := hv
        have hsum : (v k) ^ 2 ≤ vecNormSq v :=
          Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ k)
        linarith
      exact (abs_le_of_sq_le_sq (by simpa using hk) (by norm_num))
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hS_ne : S.Nonempty := by
    refine ⟨fun k => if k = ⟨0, hn⟩ then 1 else 0, ?_⟩
    show vecNormSq _ = 1; unfold vecNormSq; simp
  have hcont : Continuous (fun v : Fin n → ℝ => dotProduct v (H.mulVec v)) := by
    have heq : (fun v : Fin n → ℝ => dotProduct v (H.mulVec v)) =
        fun v => ∑ i : Fin n, v i * ∑ j : Fin n, H i j * v j := rfl
    rw [heq]
    exact cont_sum Finset.univ fun i _ =>
      (continuous_apply i).mul (cont_sum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply j))
  obtain ⟨v0, hv0S, hv0min⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  have hv0_ne : v0 ≠ 0 := by
    intro h0; subst h0; simp [S, vecNormSq] at hv0S
  have hqpos : 0 < dotProduct v0 (H.mulVec v0) := hpos v0 hv0_ne
  refine lt_of_lt_of_le hqpos ?_
  apply le_csInf (minEig_set_nonempty hn H)
  rintro q ⟨v, hv, rfl⟩
  exact hv0min hv

private lemma gramG_quad_nonneg {n d m : ℕ} (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (W : Fin m → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * v j *
      ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W r) (x i)) * relu (vecDot (W r) (x j))) := by
  have heq : (∑ i : Fin n, ∑ j : Fin n, v i * v j *
      ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W r) (x i)) * relu (vecDot (W r) (x j)))) =
      (m : ℝ)⁻¹ * ∑ r : Fin m, (∑ i : Fin n, v i * relu (vecDot (W r) (x i))) ^ 2 := by
    calc _ = (m : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m,
          (v i * relu (vecDot (W r) (x i))) * (v j * relu (vecDot (W r) (x j))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [← mul_assoc, mul_comm (v i * v j) _, mul_assoc, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro r _; ring
      _ = (m : ℝ)⁻¹ * ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          (v i * relu (vecDot (W r) (x i))) * (v j * relu (vecDot (W r) (x j))) := by
          congr 1
          conv_lhs =>
            arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = (m : ℝ)⁻¹ * ∑ r : Fin m, (∑ i : Fin n, v i * relu (vecDot (W r) (x i))) ^ 2 := by
          congr 1; apply Finset.sum_congr rfl; intro r _
          rw [sq, Finset.sum_mul_sum]
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun r _ => sq_nonneg _)

-- ============================================================================
-- Helper lemmas: Gaussian laws, anti-concentration, tails, and Hoeffding
-- ============================================================================

private instance instIsProbStdGauss (d : ℕ) : IsProbabilityMeasure (stdGauss d) := by
  unfold stdGauss; infer_instance

private instance instIsProbWInitLaw (m d : ℕ) : IsProbabilityMeasure (wInitLaw m d) := by
  unfold wInitLaw; infer_instance

private instance instIsProbRademacher : IsProbabilityMeasure rademacherLaw := by
  constructor
  unfold rademacherLaw
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private instance instIsProbAInitLaw (m : ℕ) : IsProbabilityMeasure (aInitLaw m) := by
  unfold aInitLaw; infer_instance

private instance instIsProbInitLaw (m d : ℕ) : IsProbabilityMeasure (initLaw m d) := by
  unfold initLaw; infer_instance

private lemma hasLaw_vecDot_stdGauss_var {d : ℕ} (x : Fin d → ℝ) :
    HasLaw (fun w : Fin d → ℝ => vecDot w x)
      (gaussianReal 0 ⟨vecNormSq x, vecNormSq_nonneg x⟩) (stdGauss d) := by
  have haux : ∀ s : Finset (Fin d),
      HasLaw (fun w : Fin d → ℝ => ∑ k ∈ s, w k * x k)
        (gaussianReal 0 ⟨∑ k ∈ s, (x k) ^ 2, Finset.sum_nonneg fun k _ => sq_nonneg _⟩)
        (stdGauss d) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hmap : Measure.map (fun _ : Fin d → ℝ => (0 : ℝ)) (stdGauss d) = Measure.dirac 0 := by
        rw [Measure.map_const, measure_univ, one_smul]
      exact { aemeasurable := measurable_const.aemeasurable
              map_eq := by change Measure.map (fun _ : Fin d → ℝ => (0 : ℝ)) (stdGauss d) = gaussianReal 0 0; rw [hmap]; simp [gaussianReal] }
    | insert a s ha ih =>
      have hcoord : HasLaw (fun w : Fin d → ℝ => w a) (gaussianReal 0 1) (stdGauss d) :=
        { aemeasurable := (measurable_pi_apply a).aemeasurable
          map_eq := (measurePreserving_eval _ a).map_eq }
      have hterm : HasLaw (fun w : Fin d → ℝ => w a * x a)
          (gaussianReal 0 ⟨(x a) ^ 2, sq_nonneg _⟩) (stdGauss d) := by
        have hmap := gaussianReal_map_mul_const (μ := 0) (v := 1) (x a)
        have hm_term : Measurable (fun w : Fin d → ℝ => w a * x a) := (measurable_pi_apply a).mul measurable_const
        exact { aemeasurable := hm_term.aemeasurable
                map_eq := by
                  have h1 : Measure.map (fun w : Fin d → ℝ => w a * x a) (stdGauss d) =
                      Measure.map (fun z : ℝ => z * x a) (Measure.map (fun w : Fin d → ℝ => w a) (stdGauss d)) :=
                    (Measure.map_map (measurable_id.mul_const (x a)) (measurable_pi_apply a)).symm
                  rw [h1, hcoord.map_eq, hmap]
                  have hm0 : x a * 0 = 0 := by ring
                  have hv0 : (⟨(x a) ^ 2, sq_nonneg (x a)⟩ : ℝ≥0) * 1 = ⟨(x a) ^ 2, sq_nonneg (x a)⟩ := mul_one _
                  rw [hm0]; congr 1 }
      have hindep_base : iIndepFun (fun k (w : Fin d → ℝ) => w k) (stdGauss d) :=
        iIndepFun_pi (fun _ => aemeasurable_id)
      have hindep_pair : IndepFun (fun w : Fin d → ℝ => w a * x a)
          (fun w : Fin d → ℝ => ∑ k ∈ s, w k * x k) (stdGauss d) := by
        have hdisj : Disjoint ({a} : Set (Fin d)) (s : Set (Fin d)) := by
          simpa [Set.disjoint_singleton_left] using ha
        have h := hindep_base.indepFun_finset {a} s (by simpa using hdisj)
          (fun k => measurable_pi_apply k)
        let f1 : ({a} : Finset (Fin d)) → ℝ := fun k => k.1
        have hf : Measurable (fun g : ({a} : Finset (Fin d)) → ℝ => g ⟨a, Finset.mem_singleton_self a⟩ * x a) :=
          (measurable_pi_apply _).mul_const _
        have hg : Measurable (fun g : s → ℝ => ∑ k : s, g k * x k.1) :=
          meas_sum Finset.univ fun k _ => (measurable_pi_apply k).mul_const _
        have hcomp := h.comp hf hg
        refine hcomp.congr ?_ ?_
        · exact ae_of_all _ fun w => rfl
        · exact ae_of_all _ fun w => by change ∑ k : s, w k.1 * x k.1 = ∑ k ∈ s, w k * x k; exact Finset.sum_coe_sort s (fun k => w k * x k)
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hindep_pair hterm ih
      have hfeq : (fun w : Fin d → ℝ => ∑ k ∈ insert a s, w k * x k) =
          (fun w : Fin d → ℝ => w a * x a) + (fun w : Fin d → ℝ => ∑ k ∈ s, w k * x k) := by
        funext w; exact Finset.sum_insert ha
      rw [hfeq]
      have hpar : gaussianReal (0 + 0) (⟨(x a) ^ 2, sq_nonneg _⟩ + ⟨∑ k ∈ s, (x k) ^ 2, Finset.sum_nonneg fun k _ => sq_nonneg _⟩) =
          gaussianReal 0 ⟨∑ k ∈ insert a s, (x k) ^ 2, Finset.sum_nonneg fun k _ => sq_nonneg _⟩ := by
        have h1 : (0 : ℝ) + 0 = 0 := by ring
        rw [h1]; congr 1; apply Subtype.ext; exact (Finset.sum_insert ha).symm
      rw [hpar] at hadd
      exact { aemeasurable := (hterm.aemeasurable.add ih.aemeasurable), map_eq := hadd }
  exact haux Finset.univ

private lemma hasLaw_vecDot_stdGauss {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1) :
    HasLaw (fun w : Fin d → ℝ => vecDot w x) (gaussianReal 0 1) (stdGauss d) := by
  have h := hasLaw_vecDot_stdGauss_var x
  have hv : (⟨vecNormSq x, vecNormSq_nonneg x⟩ : ℝ≥0) = 1 := by ext; exact hx
  rwa [hv] at h

private lemma measurable_vecDot_right {d : ℕ} (x : Fin d → ℝ) :
    Measurable (fun w : Fin d → ℝ => vecDot w x) :=
  meas_sum Finset.univ (f := fun (k : Fin d) (w : Fin d → ℝ) => w k * x k) fun k _ => (measurable_pi_apply k).mul_const _

private lemma measurable_relu_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun a => relu (f a)) := by
  have hc : Continuous relu := continuous_id.max continuous_const
  exact hc.measurable.comp hf

private lemma continuous_relu : Continuous relu := continuous_id.max continuous_const

private lemma continuous_vecDot_right {d : ℕ} (x : Fin d → ℝ) :
    Continuous (fun w : Fin d → ℝ => vecDot w x) :=
  cont_sum Finset.univ (f := fun (k : Fin d) (w : Fin d → ℝ) => w k * x k) fun k _ => (continuous_apply k).mul continuous_const

private lemma continuous_nnPred_joint {d m : ℕ} (x : Fin d → ℝ) :
    Continuous (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => nnPred p.1 p.2 x) := by
  unfold nnPred
  refine continuous_const.mul (cont_sum Finset.univ (f := fun (r : Fin m) (p : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) => p.2 r * relu (vecDot (p.1 r) x)) fun r _ => ?_)
  have ha : Continuous (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => p.2 r) :=
    (continuous_apply r).comp continuous_snd
  have hw : Continuous (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => p.1 r) :=
    (continuous_apply r).comp continuous_fst
  exact ha.mul (continuous_relu.comp ((continuous_vecDot_right x).comp hw))

private lemma measurable_initErrSq {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) :
    Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
      vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i)) :=
  (cont_sum Finset.univ (f := fun (i : Fin n) (p : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) => (nnPred p.1 p.2 (x i) - y i) ^ 2) fun i _ =>
    ((continuous_nnPred_joint (x i)).sub continuous_const).pow 2).measurable

private lemma measurable_gramMat_entry {n d m : ℕ} (x : Fin n → Fin d → ℝ) (i j : Fin n) :
    Measurable (fun W0 : Fin m → Fin d → ℝ => gramMat x W0 i j) := by
  unfold gramMat
  refine measurable_const.mul (meas_sum Finset.univ (f := fun (r : Fin m) (W0 : Fin m → Fin d → ℝ) => if 0 ≤ vecDot (W0 r) (x i) ∧ 0 ≤ vecDot (W0 r) (x j) then (1 : ℝ) else 0) fun r _ => ?_)
  have hi : MeasurableSet { W0 : Fin m → Fin d → ℝ | 0 ≤ vecDot (W0 r) (x i) } :=
    measurableSet_le measurable_const ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r))
  have hj : MeasurableSet { W0 : Fin m → Fin d → ℝ | 0 ≤ vecDot (W0 r) (x j) } :=
    measurableSet_le measurable_const ((measurable_vecDot_right (x j)).comp (measurable_pi_apply r))
  exact Measurable.ite (hi.inter hj) measurable_const measurable_const

private lemma measurable_gramMat_bad {n d m : ℕ} (x : Fin n → Fin d → ℝ) (ε : ℝ) :
    MeasurableSet (⋃ i : Fin n, ⋃ j : Fin n,
      { W0 : Fin m → Fin d → ℝ | ε ≤ |gramMat x W0 i j - gramInf x i j| }) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    measurableSet_le measurable_const ((measurable_gramMat_entry x i j).sub measurable_const).abs

private lemma vecNorm_eq_one_of_sq {d : ℕ} {x : Fin d → ℝ} (hx : vecNormSq x = 1) :
    vecNorm x = 1 := by
  unfold vecNorm; rw [hx, Real.sqrt_one]

private lemma reluInd_mul_eq_ite (a b : ℝ) :
    reluInd a * reluInd b = if 0 ≤ a ∧ 0 ≤ b then (1 : ℝ) else 0 := by
  unfold reluInd
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp [ha, hb]

private lemma stdGauss_prob_abs_le {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    (stdGauss d).real { w | |vecDot w x| ≤ R } ≤ 2 * R / Real.sqrt (2 * Real.pi) := by
  have hlaw := hasLaw_vecDot_stdGauss x hx
  have hpre : { w : Fin d → ℝ | |vecDot w x| ≤ R } =
      (fun w => vecDot w x) ⁻¹' Set.Icc (-R) R := by
    ext w; exact @abs_le ℝ _ _ _ _ _
  rw [hpre, Measure.real, ← Measure.map_apply (measurable_vecDot_right x) measurableSet_Icc,
    hlaw.map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Icc]
  have hbound : ∫⁻ z in Set.Icc (-R) R, gaussianPDF 0 1 z ∂volume ≤
      ∫⁻ _ in Set.Icc (-R) R, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) ∂volume := by
    apply setLIntegral_mono' measurableSet_Icc
    intro z _
    unfold gaussianPDF gaussianPDFReal
    apply ENNReal.ofReal_le_ofReal
    simp only [NNReal.coe_one, mul_one, sub_zero, one_div]
    have hexp : Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg z]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
          rw [neg_div]; exact hexp
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
  calc (∫⁻ z in Set.Icc (-R) R, gaussianPDF 0 1 z ∂volume).toReal
      ≤ (∫⁻ _ in Set.Icc (-R) R, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) ∂volume).toReal :=
        ENNReal.toReal_mono (by
          rw [setLIntegral_const]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [Real.volume_Icc])) hbound
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (volume (Set.Icc (-R) R)).toReal := by
        rw [setLIntegral_const, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * R) := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    _ = 2 * R / Real.sqrt (2 * Real.pi) := by ring

private lemma stdGauss_prob_abs_gt {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGauss d).real { w | t < |vecDot w x| } ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have hlaw := hasLaw_vecDot_stdGauss x hx
  have hsubG : HasSubgaussianMGF (fun w : Fin d → ℝ => vecDot w x) 1 (stdGauss d) := by
    refine ⟨fun u => ?_, fun u => ?_⟩
    · have hmgf : Integrable (fun z : ℝ => Real.exp (u * z)) (gaussianReal 0 1) := by
        have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) u
        exact h
      rw [← hlaw.map_eq] at hmgf
      exact hmgf.comp_aemeasurable hlaw.aemeasurable
    · rw [mgf_gaussianReal hlaw u]
      simp [le_refl]
  have hpos : (stdGauss d).real { w | t ≤ vecDot w x } ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsubG.measure_ge_le ht
  have hneg : (stdGauss d).real { w | t ≤ -vecDot w x } ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsubG.neg.measure_ge_le ht
  have hsub : { w : Fin d → ℝ | t < |vecDot w x| } ⊆
      { w | t ≤ vecDot w x } ∪ { w | t ≤ -vecDot w x } := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at hw ⊢
    rcases lt_abs.mp hw with h | h
    · left; exact le_of_lt h
    · right; exact le_of_lt h
  calc (stdGauss d).real { w | t < |vecDot w x| }
      ≤ (stdGauss d).real ({ w | t ≤ vecDot w x } ∪ { w | t ≤ -vecDot w x }) :=
        measureReal_mono hsub
    _ ≤ (stdGauss d).real { w | t ≤ vecDot w x } +
        (stdGauss d).real { w | t ≤ -vecDot w x } := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / 2) + Real.exp (-t ^ 2 / 2) := add_le_add hpos hneg
    _ = 2 * Real.exp (-t ^ 2 / 2) := by ring

private lemma stdGauss_prob_nonneg_eq_half {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1) :
    (stdGauss d).real { w | 0 ≤ vecDot w x } = 1 / 2 := by
  have hlaw := hasLaw_vecDot_stdGauss x hx
  have hpre : { w : Fin d → ℝ | 0 ≤ vecDot w x } = (fun w => vecDot w x) ⁻¹' Set.Ici 0 := rfl
  have hzero : (gaussianReal 0 1) {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    have hmeas : AEMeasurable (gaussianPDF 0 1) volume := (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
    exact (withDensity_apply_eq_zero' hmeas).mpr (measure_mono_null Set.inter_subset_right Real.volume_singleton)
  have hsym : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Iic 0) := by
    have hneg_map : Measure.map Neg.neg (gaussianReal 0 1) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hm : Measure.real (gaussianReal 0 1) (Set.Iic 0) =
        Measure.real (Measure.map Neg.neg (gaussianReal 0 1)) (Set.Iic 0) := by rw [hneg_map]
    rw [hm]; unfold Measure.real; rw [Measure.map_apply measurable_neg measurableSet_Iic]
    have hpre2 : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext z; simp
    rw [hpre2]
  have hsum : (gaussianReal 0 1).real (Set.Ici 0) + (gaussianReal 0 1).real (Set.Iic 0) = 1 := by
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
      ext z; simp [le_total]
    have hinter : Set.Ici (0 : ℝ) ∩ Set.Iic 0 = {0} := by
      ext z; simp [le_antisymm_iff, and_comm]
    have hadd := measureReal_union_add_inter (μ := gaussianReal 0 1) (s := Set.Ici (0 : ℝ)) (t := Set.Iic (0 : ℝ))
      measurableSet_Iic
    rw [hunion, hinter, probReal_univ] at hadd
    have hz : (gaussianReal 0 1).real {0} = 0 := by simp [Measure.real, hzero]
    linarith
  have heq : (stdGauss d).real { w | 0 ≤ vecDot w x } = (gaussianReal 0 1).real (Set.Ici 0) := by
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_vecDot_right x) measurableSet_Ici,
      hlaw.map_eq]; rfl
  linarith

private lemma gramInf_diag {n d : ℕ} (x : Fin n → Fin d → ℝ) (i : Fin n)
    (hx : vecNormSq (x i) = 1) :
    gramInf x i i = 1 / 2 := by
  unfold gramInf
  have hsimp : (fun w : Fin d → ℝ =>
      vecDot (x i) (x i) * (if 0 ≤ vecDot w (x i) ∧ 0 ≤ vecDot w (x i) then (1 : ℝ) else 0)) =
      Set.indicator { w | 0 ≤ vecDot w (x i) } (fun _ => (1 : ℝ)) := by
    funext w
    rw [vecDot_self, hx, one_mul]
    simp [Set.indicator]
  rw [hsimp]; rw [show (fun _ : Fin d → ℝ => (1 : ℝ)) = 1 from rfl, integral_indicator_one (measurableSet_le measurable_const (measurable_vecDot_right (x i)))]
  exact stdGauss_prob_nonneg_eq_half (x i) hx

private lemma minEig_gramInf_le_half {n d : ℕ} (hn : 0 < n)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i : Fin n, vecNormSq (x i) = 1) :
    minEig (gramInf x) ≤ 1 / 2 := by
  let i0 : Fin n := ⟨0, hn⟩
  calc minEig (gramInf x) ≤ gramInf x i0 i0 := minEig_le_diag hn (gramInf x) i0
    _ = 1 / 2 := gramInf_diag x i0 (hx i0)

private lemma stdGauss_integral_relu_sq {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1) :
    ∫ w, (relu (vecDot w x)) ^ 2 ∂(stdGauss d) = 1 / 2 := by
  have hlaw := hasLaw_vecDot_stdGauss x hx
  have h1 : ∫ w, (relu (vecDot w x)) ^ 2 ∂(stdGauss d) =
      ∫ z, (relu z) ^ 2 ∂(gaussianReal 0 1) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by
      exact (continuous_max.comp (continuous_id.prodMk continuous_const)).pow 2 |>.aestronglyMeasurable)]
  rw [h1]
  have hvar : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop : AEMeasurable (fun x : ℝ => x) (gaussianReal 0 1)), integral_id_gaussianReal] at hv
    simpa using hv
  have hneg_map : Measure.map Neg.neg (gaussianReal 0 1) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hsym : ∫ z, (relu (-z)) ^ 2 ∂(gaussianReal 0 1) = ∫ z, (relu z) ^ 2 ∂(gaussianReal 0 1) := by
    conv_rhs => rw [← hneg_map]
    rw [integral_map measurable_neg.aemeasurable (by
      exact (continuous_max.comp (continuous_id.prodMk continuous_const)).pow 2 |>.aestronglyMeasurable)]
  have hpoint : ∀ z : ℝ, (relu z) ^ 2 + (relu (-z)) ^ 2 = z ^ 2 := by
    intro z
    unfold relu
    cases le_total 0 z with
    | inl h => simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    | inr h => simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hint_z2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
    have hmem : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    exact hmem.integrable_sq
  have hint_r : Integrable (fun z : ℝ => (relu z) ^ 2) (gaussianReal 0 1) := by
    refine hint_z2.mono' ((continuous_max.comp (continuous_id.prodMk continuous_const)).pow 2 |>.aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hr := relu_le_abs z
      nlinarith [sq_abs z]
  have hint_rn : Integrable (fun z : ℝ => (relu (-z)) ^ 2) (gaussianReal 0 1) := by
    refine hint_z2.mono' (((continuous_max.comp (continuous_neg.prodMk continuous_const)).pow 2).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hr := relu_le_abs (-z)
      rw [abs_neg] at hr
      nlinarith [sq_abs z]
  have hadd : ∫ z, (relu z) ^ 2 ∂(gaussianReal 0 1) + ∫ z, (relu (-z)) ^ 2 ∂(gaussianReal 0 1) =
      ∫ z, z ^ 2 ∂(gaussianReal 0 1) := by
    rw [← integral_add hint_r hint_rn]
    exact integral_congr_ae (ae_of_all _ hpoint)
  linarith

private lemma rademacher_ae :
    ∀ᵐ a ∂rademacherLaw, a = 1 ∨ a = -1 := by
  rw [ae_iff]
  unfold rademacherLaw
  have hs : { a : ℝ | ¬(a = 1 ∨ a = -1) } = {1, -1}ᶜ := by ext a; simp [not_or]
  rw [hs]
  simp [Measure.dirac_apply' _ (Set.to_countable _).measurableSet.compl]

private lemma aInitLaw_ae (m : ℕ) :
    ∀ᵐ a ∂(aInitLaw m), ∀ r : Fin m, a r = 1 ∨ a r = -1 := by
  rw [ae_all_iff]
  intro r
  have hmp : MeasurePreserving (fun a : Fin m → ℝ => a r) (aInitLaw m) rademacherLaw :=
    measurePreserving_eval _ r
  exact hmp.quasiMeasurePreserving.ae rademacher_ae

private lemma rademacher_integral (f : ℝ → ℝ) :
    ∫ a, f a ∂rademacherLaw = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  unfold rademacherLaw
  have hne : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [integral_add_measure
    ((integrable_dirac (by norm_num)).smul_measure hne)
    ((integrable_dirac (by norm_num)).smul_measure hne)]
  simp [integral_smul_measure, integral_dirac]

private lemma rademacher_integrable (f : ℝ → ℝ) : Integrable f rademacherLaw := by
  unfold rademacherLaw
  exact (integrable_dirac (by norm_num)).smul_measure (by norm_num) |>.add_measure
    ((integrable_dirac (by norm_num)).smul_measure (by norm_num))

private lemma markov_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hnn : ∀ᵐ ω ∂μ, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    μ.real { ω | t ≤ f ω } ≤ (∫ ω, f ω ∂μ) / t := by
  have h := mul_meas_ge_le_integral_of_nonneg hnn hf t
  exact (le_div_iff₀' ht).mpr h

private lemma markov_prob_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hnn : ∀ᵐ ω ∂μ, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) {δ : ℝ}
    (hbound : (∫ ω, f ω ∂μ) / t ≤ δ) :
    μ.real { ω | f ω < t } ≥ 1 - δ := by
  have hmeas : NullMeasurableSet { ω | t ≤ f ω } μ :=
    hf.aemeasurable.nullMeasurable measurableSet_Ici
  have hcomp : { ω | f ω < t } = { ω | t ≤ f ω }ᶜ := by ext ω; simp
  rw [hcomp, measureReal_compl₀ hmeas, probReal_univ]
  have hm := markov_real hf hnn ht
  linarith

private lemma initLaw_expected_sq_err_le {n d m : ℕ} (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ i : Fin n, vecNormSq (x i) = 1) (hy : ∀ i : Fin n, |y i| ≤ C) :
    ∫ p, vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) ∂(initLaw m d) ≤
      (n : ℝ) * (C ^ 2 + 1) ∧
    Integrable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
      vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i)) (initLaw m d) := by
  have hint_single : ∀ i : Fin n,
      Integrable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
        (nnPred p.1 p.2 (x i) - y i) ^ 2) (initLaw m d) ∧
      ∫ p, (nnPred p.1 p.2 (x i) - y i) ^ 2 ∂(initLaw m d) = (y i) ^ 2 + 1 / 2 := by
    intro i
    have hrelu_int : ∀ r : Fin m,
        Integrable (fun W : Fin m → Fin d → ℝ => (relu (vecDot (W r) (x i))) ^ 2) (wInitLaw m d) := by
      intro r
      have hmp : MeasurePreserving (fun W : Fin m → Fin d → ℝ => W r) (wInitLaw m d) (stdGauss d) :=
        measurePreserving_eval _ r
      have hlaw := hasLaw_vecDot_stdGauss (x i) (hx i)
      have hz2 : Integrable (fun z : ℝ => (relu z) ^ 2) (gaussianReal 0 1) := by
        refine (memLp_id_gaussianReal 2).integrable_sq.mono'
          ((continuous_max.comp (continuous_id.prodMk continuous_const)).pow 2 |>.aestronglyMeasurable) ?_
        exact ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hr := relu_le_abs z; calc relu z ^ 2 ≤ |z| ^ 2 := by nlinarith [hr.1, hr.2]
            _ = z ^ 2 := sq_abs z
      have hw : Integrable (fun w : Fin d → ℝ => (relu (vecDot w (x i))) ^ 2) (stdGauss d) := by
        have hcomp : Integrable ((fun z : ℝ => (relu z) ^ 2) ∘ fun w => vecDot w (x i)) (stdGauss d) := by
          have hsm : AEStronglyMeasurable (fun z : ℝ => (relu z) ^ 2) (Measure.map (fun w => vecDot w (x i)) (stdGauss d)) :=
            (continuous_max.comp (continuous_id.prodMk continuous_const)).pow 2 |>.aestronglyMeasurable
          rw [← integrable_map_measure hsm hlaw.aemeasurable, hlaw.map_eq]; exact hz2
        exact hcomp
      rw [← hmp.map_eq] at hw
      exact hw.comp_aemeasurable hmp.measurable.aemeasurable
    have hnn_int_W : ∀ W : Fin m → Fin d → ℝ,
        Integrable (fun a : Fin m → ℝ => (nnPred W a (x i) - y i) ^ 2) (aInitLaw m) := by
      intro W
      have hbd : ∀ᵐ a ∂(aInitLaw m),
          ‖(nnPred W a (x i) - y i) ^ 2‖ ≤
            ((Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, |relu (vecDot (W r) (x i))| + |y i|) ^ 2 := by
        filter_upwards [aInitLaw_ae m] with a ha
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have habs : |nnPred W a (x i) - y i| ≤
            (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, |relu (vecDot (W r) (x i))| + |y i| := by
          calc |nnPred W a (x i) - y i|
              ≤ |nnPred W a (x i)| + |y i| := abs_sub _ _
            _ ≤ (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, |a r * relu (vecDot (W r) (x i))| + |y i| := by
                apply add_le_add_left
                unfold nnPred
                rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
                exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                  (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ = _ := by
                congr 2; apply Finset.sum_congr rfl; intro r _
                rw [abs_mul]
                rcases ha r with hr | hr <;> simp [hr]
        nlinarith [abs_nonneg (nnPred W a (x i) - y i), sq_abs (nnPred W a (x i) - y i)]
      have hcont : Continuous (fun a : Fin m → ℝ => (nnPred W a (x i) - y i) ^ 2) := by
        unfold nnPred
        exact ((continuous_const.mul (cont_sum Finset.univ fun r _ =>
          (continuous_apply r).mul continuous_const)).sub continuous_const).pow 2
      exact (integrable_const _).mono' hcont.aestronglyMeasurable hbd
    have hinner_eval : ∀ W : Fin m → Fin d → ℝ,
        ∫ a, (nnPred W a (x i) - y i) ^ 2 ∂(aInitLaw m) =
          (y i) ^ 2 + (m : ℝ)⁻¹ * ∑ r : Fin m, (relu (vecDot (W r) (x i))) ^ 2 := by
      intro W
      have hindep_a : iIndepFun (fun r (a : Fin m → ℝ) => a r) (aInitLaw m) :=
        iIndepFun_pi (fun _ => aemeasurable_id)
      have ha_zero : ∀ r : Fin m, ∫ a, a r ∂(aInitLaw m) = 0 := fun r => by
        have hmp := measurePreserving_eval (fun _ : Fin m => rademacherLaw) r
        have h1 : ∫ a, a r ∂(aInitLaw m) = ∫ z, z ∂rademacherLaw := by
          rw [← hmp.map_eq]
          exact (integral_map hmp.measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
        rw [h1, rademacher_integral]; norm_num
      have ha_mul : ∀ r s : Fin m, ∫ a, a r * a s ∂(aInitLaw m) = if r = s then 1 else 0 := by
        intro r s
        by_cases hrs : r = s
        · subst hrs; simp only [ite_true]
          have hcongr : (fun a : Fin m → ℝ => a r * a r) =ᵐ[aInitLaw m] fun _ => (1 : ℝ) := by
            filter_upwards [aInitLaw_ae m] with a ha
            rcases ha r with hr | hr <;> norm_num [hr]
          rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
        · simp only [hrs, ite_false]
          have hind := hindep_a.indepFun hrs
          have hm_eq := hind.integral_mul_eq_mul_integral (measurable_pi_apply r).aestronglyMeasurable (measurable_pi_apply s).aestronglyMeasurable
          change ∫ a, a r * a s ∂(aInitLaw m) = (∫ a, a r ∂(aInitLaw m)) * (∫ a, a s ∂(aInitLaw m)) at hm_eq
          rw [hm_eq, ha_zero r, zero_mul]
      have haint : ∀ r : Fin m, Integrable (fun a : Fin m → ℝ => a r) (aInitLaw m) := fun r => by
        refine (integrable_const (1 : ℝ)).mono' (measurable_pi_apply r).aestronglyMeasurable ?_
        filter_upwards [aInitLaw_ae m] with a ha
        rcases ha r with hr | hr <;> simp [hr]
      have hamul_int : ∀ r s : Fin m,
          Integrable (fun a : Fin m → ℝ => a r * a s) (aInitLaw m) := fun r s => by
        refine (integrable_const (1 : ℝ)).mono'
          ((measurable_pi_apply r).mul (measurable_pi_apply s)).aestronglyMeasurable ?_
        filter_upwards [aInitLaw_ae m] with a ha
        rcases ha r with hr | hr <;> rcases ha s with hs | hs <;> simp [hr, hs]
      let g : Fin m → ℝ := fun r => relu (vecDot (W r) (x i))
      have hexp : (fun a : Fin m → ℝ => (nnPred W a (x i) - y i) ^ 2) = fun a =>
          (y i) ^ 2 + (-2 * y i * (Real.sqrt (m : ℝ))⁻¹) * (∑ r : Fin m, a r * g r) +
          (m : ℝ)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, (a r * a s) * (g r * g s) := by
        funext a
        unfold nnPred
        have hsq_m : ((Real.sqrt (m : ℝ))⁻¹) ^ 2 = (m : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        have hss : (∑ r : Fin m, a r * g r) ^ 2 =
            ∑ r : Fin m, ∑ s : Fin m, (a r * a s) * (g r * g s) := by
          rw [sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro s _; ring
        calc ((Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a r * g r - y i) ^ 2
            = (y i) ^ 2 + (-2 * y i * (Real.sqrt (m : ℝ))⁻¹) * ∑ r : Fin m, a r * g r +
              ((Real.sqrt (m : ℝ))⁻¹) ^ 2 * (∑ r : Fin m, a r * g r) ^ 2 := by ring
          _ = _ := by rw [hsq_m, hss]
      rw [hexp]
      have ht1 : Integrable (fun _ : Fin m → ℝ => (y i) ^ 2) (aInitLaw m) := integrable_const _
      have ht2 : Integrable (fun a : Fin m → ℝ =>
          (-2 * y i * (Real.sqrt (m : ℝ))⁻¹) * ∑ r : Fin m, a r * g r) (aInitLaw m) :=
        (integrable_finsetSum Finset.univ fun r _ => (haint r).mul_const (g r)).const_mul _
      have ht3 : Integrable (fun a : Fin m → ℝ =>
          (m : ℝ)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, (a r * a s) * (g r * g s)) (aInitLaw m) :=
        (integrable_finsetSum Finset.univ fun r _ => integrable_finsetSum Finset.univ fun s _ =>
          (hamul_int r s).mul_const _).const_mul _
      have hadd1 := integral_add (ht1.add ht2) ht3
      have hadd2 := integral_add ht1 ht2
      change ∫ a, ((y i) ^ 2 + (-2 * y i * (Real.sqrt (m : ℝ))⁻¹) * ∑ r : Fin m, a r * g r) + (m : ℝ)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, (a r * a s) * (g r * g s) ∂(aInitLaw m) = _
      rw [show (∫ a, ((y i) ^ 2 + (-2 * y i * (Real.sqrt (m : ℝ))⁻¹) * ∑ r : Fin m, a r * g r) + (m : ℝ)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, (a r * a s) * (g r * g s) ∂(aInitLaw m)) = (∫ a, ((y i) ^ 2 + (-2 * y i * (Real.sqrt (m : ℝ))⁻¹) * ∑ r : Fin m, a r * g r) ∂(aInitLaw m)) + ∫ a, (m : ℝ)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, (a r * a s) * (g r * g s) ∂(aInitLaw m) from hadd1,
        show (∫ a, ((y i) ^ 2 + (-2 * y i * (Real.sqrt (m : ℝ))⁻¹) * ∑ r : Fin m, a r * g r) ∂(aInitLaw m)) = (∫ _ : Fin m → ℝ, (y i) ^ 2 ∂(aInitLaw m)) + ∫ a, (-2 * y i * (Real.sqrt (m : ℝ))⁻¹) * ∑ r : Fin m, a r * g r ∂(aInitLaw m) from hadd2,
        integral_const,
        probReal_univ, one_smul, integral_const_mul,
        integral_finsetSum Finset.univ fun r _ => (haint r).mul_const _,
        integral_const_mul,
        integral_finsetSum Finset.univ fun r _ => integrable_finsetSum Finset.univ fun s _ =>
          (hamul_int r s).mul_const _]
      have hz2 : ∑ r : Fin m, ∫ a, a r * g r ∂(aInitLaw m) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [integral_mul_const, ha_zero r, zero_mul]
      rw [hz2, mul_zero, add_zero]
      congr 2
      apply Finset.sum_congr rfl; intro r _
      rw [integral_finsetSum Finset.univ fun s _ => (hamul_int r s).mul_const _]
      have hsr : ∑ s : Fin m, ∫ a, (a r * a s) * (g r * g s) ∂(aInitLaw m) = (g r) ^ 2 := by
        calc _ = ∑ s : Fin m, (if r = s then (1 : ℝ) else 0) * (g r * g s) := by
              apply Finset.sum_congr rfl; intro s _
              rw [integral_mul_const, ha_mul r s]
          _ = g r * g r := by simp
          _ = (g r) ^ 2 := (sq _).symm
      exact hsr
    have hcont_joint : Continuous (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
        (nnPred p.1 p.2 (x i) - y i) ^ 2) :=
      ((continuous_nnPred_joint (x i)).sub continuous_const).pow 2
    have hdom_int : Integrable (fun W : Fin m → Fin d → ℝ =>
        (y i) ^ 2 + (m : ℝ)⁻¹ * ∑ r : Fin m, (relu (vecDot (W r) (x i))) ^ 2) (wInitLaw m d) :=
      (integrable_const _).add ((integrable_finsetSum Finset.univ fun r _ => hrelu_int r).const_mul _)
    have hint_prod : Integrable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
        (nnPred p.1 p.2 (x i) - y i) ^ 2) (initLaw m d) := by
      unfold initLaw; rw [integrable_prod_iff hcont_joint.aestronglyMeasurable]
      refine ⟨ae_of_all _ hnn_int_W, ?_⟩
      have heq_norm : (fun W : Fin m → Fin d → ℝ =>
          ∫ a, ‖(nnPred W a (x i) - y i) ^ 2‖ ∂(aInitLaw m)) =
          fun W => (y i) ^ 2 + (m : ℝ)⁻¹ * ∑ r : Fin m, (relu (vecDot (W r) (x i))) ^ 2 := by
        funext W
        calc _ = ∫ a, (nnPred W a (x i) - y i) ^ 2 ∂(aInitLaw m) :=
              integral_congr_ae (ae_of_all _ fun a => Real.norm_of_nonneg (sq_nonneg _))
          _ = _ := hinner_eval W
      rw [heq_norm]
      exact hdom_int
    refine ⟨hint_prod, ?_⟩
    rw [initLaw, integral_prod _ hint_prod]
    simp_rw [hinner_eval]
    rw [integral_add (integrable_const _)
      ((integrable_finsetSum Finset.univ fun r _ => hrelu_int r).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun r _ => hrelu_int r]
    have hterm : ∀ r : Fin m,
        ∫ W, (relu (vecDot (W r) (x i))) ^ 2 ∂(wInitLaw m d) = 1 / 2 := fun r => by
      have hmp := measurePreserving_eval (fun _ : Fin m => stdGauss d) r
      have hsm : AEStronglyMeasurable (fun w : Fin d → ℝ => (relu (vecDot w (x i))) ^ 2) (Measure.map (fun W : Fin m → Fin d → ℝ => W r) (wInitLaw m d)) :=
        (continuous_relu.comp (continuous_vecDot_right (x i))).pow 2 |>.aestronglyMeasurable
      change ∫ W, (fun w : Fin d → ℝ => (relu (vecDot w (x i))) ^ 2) (W r) ∂(wInitLaw m d) = 1 / 2
      rw [← integral_map hmp.measurable.aemeasurable hsm, show Measure.map (Function.eval r) (wInitLaw m d) = stdGauss d from hmp.map_eq]
      exact stdGauss_integral_relu_sq (x i) (hx i)
    simp_rw [hterm]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hall_int : Integrable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
      vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i)) (initLaw m d) :=
    integrable_finsetSum Finset.univ fun i _ => (hint_single i).1
  refine ⟨?_, hall_int⟩
  unfold vecNormSq
  rw [integral_finsetSum Finset.univ fun i _ => (hint_single i).1]
  simp_rw [(hint_single _).2]
  calc ∑ i : Fin n, ((y i) ^ 2 + 1 / 2)
      ≤ ∑ _i : Fin n, (C ^ 2 + 1) := by
        apply Finset.sum_le_sum; intro i _
        have hyi := hy i
        have hsq : (y i) ^ 2 ≤ C ^ 2 := by rw [← sq_abs (y i)]; exact pow_le_pow_left₀ (abs_nonneg _) hyi 2
        linarith
    _ = (n : ℝ) * (C ^ 2 + 1) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- ============================================================================
-- Helper lemmas: right derivatives, ReLU chain rule, and countable-exceptional MVT
-- ============================================================================

private lemma hasDerivWithinAt_relu_comp {f : ℝ → ℝ} {t v : ℝ}
    (hf : HasDerivWithinAt f v (Set.Ici t) t) :
    ∃ g : ℝ, (g = 0 ∨ g = 1) ∧ (f t ≠ 0 → g = reluInd (f t)) ∧
      HasDerivWithinAt (fun s => relu (f s)) (g * v) (Set.Ici t) t := by
  by_cases hp : 0 < f t
  · refine ⟨1, Or.inr rfl, fun _ => by simp [reluInd, le_of_lt hp], ?_⟩
    rw [one_mul]
    have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), 0 < f s :=
      hf.continuousWithinAt.eventually (lt_mem_nhds hp)
    refine hf.congr_of_eventuallyEq ?_ (by simp [relu, max_eq_left (le_of_lt hp)])
    filter_upwards [hev] with s hs
    simp [relu, max_eq_left (le_of_lt hs)]
  · by_cases hn : f t < 0
    · refine ⟨0, Or.inl rfl, fun _ => by simp [reluInd, not_le_of_gt hn], ?_⟩
      rw [zero_mul]
      have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), f s < 0 :=
        hf.continuousWithinAt.eventually (gt_mem_nhds hn)
      refine (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr_of_eventuallyEq ?_
        (by simp [relu, max_eq_right (le_of_lt hn)])
      filter_upwards [hev] with s hs
      simp [relu, max_eq_right (le_of_lt hs)]
    · have h0 : f t = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      by_cases hv_pos : 0 < v
      · refine ⟨1, Or.inr rfl, fun h => absurd h0 h, ?_⟩
        rw [one_mul]
        have hslope : Filter.Tendsto (slope f t) (nhdsWithin t (Set.Ioi t)) (nhds v) :=
          (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
            (hf.mono Set.Ioi_subset_Ici_self)
        have hev_oi : ∀ᶠ s in nhdsWithin t (Set.Ioi t), 0 < f s := by
          filter_upwards [hslope.eventually (lt_mem_nhds hv_pos), self_mem_nhdsWithin] with s hs hst
          have hst_pos : 0 < s - t := sub_pos.mpr hst
          simp only [slope_def_field, h0, sub_zero] at hs
          exact (div_pos_iff_of_pos_right hst_pos).mp hs
        have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), relu (f s) = f s :=
          mem_nhdsWithin_Ici_of_Ioi (by simp [relu, h0])
            (by filter_upwards [hev_oi] with s hs; simp [relu, max_eq_left (le_of_lt hs)])
        exact hf.congr_of_eventuallyEq hev (by simp [relu, h0])
      · by_cases hv_neg : v < 0
        · refine ⟨0, Or.inl rfl, fun h => absurd h0 h, ?_⟩
          rw [zero_mul]
          have hslope : Filter.Tendsto (slope f t) (nhdsWithin t (Set.Ioi t)) (nhds v) :=
            (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
              (hf.mono Set.Ioi_subset_Ici_self)
          have hev_oi : ∀ᶠ s in nhdsWithin t (Set.Ioi t), f s < 0 := by
            filter_upwards [hslope.eventually (gt_mem_nhds hv_neg), self_mem_nhdsWithin] with s hs hst
            have hst_pos : 0 < s - t := sub_pos.mpr hst
            simp only [slope_def_field, h0, sub_zero] at hs
            exact (div_neg_iff.mp hs).resolve_left (fun h => not_lt_of_ge (le_of_lt hst_pos) h.2) |>.1
          have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), relu (f s) = 0 :=
            mem_nhdsWithin_Ici_of_Ioi (by simp [relu, h0])
              (by filter_upwards [hev_oi] with s hs; simp [relu, max_eq_right (le_of_lt hs)])
          exact (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr_of_eventuallyEq hev
            (by simp [relu, h0])
        · have hv0 : v = 0 := le_antisymm (le_of_not_gt hv_pos) (le_of_not_gt hv_neg)
          refine ⟨0, Or.inl rfl, fun h => absurd h0 h, ?_⟩
          rw [zero_mul]; rw [hv0] at hf
          rw [hasDerivWithinAt_iff_isLittleO] at hf ⊢
          simp only [relu, h0, max_self, sub_zero, zero_smul, smul_zero] at hf ⊢
          have hbig : (fun s => relu (f s)) =O[nhdsWithin t (Set.Ici t)] (fun s => f s) :=
            Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun s => by
              simp only [one_mul, Real.norm_eq_abs]
              have := relu_sub_abs_le (f s) 0
              simpa [relu] using this⟩
          exact hbig.trans_isLittleO hf

private lemma antitoneOn_of_right_deriv_nonpos_countable {g : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hS : S.Countable) (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ico a b, t ∉ S →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt g d (Set.Ici t) t) :
    ∀ t ∈ Set.Icc a b, g t ≤ g a := by
  intro t ht
  by_contra hlt
  push_neg at hlt
  let ε : ℝ := (g t - g a) / (2 * (t - a))
  have hta : 0 < t - a := by
    by_contra h
    have : t = a := le_antisymm (by linarith) ht.1
    subst this; linarith
  have hε_pos : 0 < ε := by positivity
  let h : ℝ → ℝ := fun s => g s - ε * (s - a)
  have hcont_h : ContinuousOn h (Set.Icc a t) :=
    (hcont.mono (Set.Icc_subset_Icc_right ht.2)).sub
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hdiff : h a < h t := by
    simp only [h, sub_self, mul_zero, sub_zero]
    have : ε * (t - a) = (g t - g a) / 2 := by
      simp only [ε]; field_simp
    linarith
  have hbad_ct : (h '' (S ∩ Set.Ico a t)).Countable :=
    (hS.mono Set.inter_subset_left).image h
  have hunc : ¬ (Set.Ioo (h a) (h t)).Countable := real_not_countable_Ioo hdiff
  have hne : (Set.Ioo (h a) (h t) \ (h '' (S ∩ Set.Ico a t))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact hunc (hbad_ct.mono hemp)
  obtain ⟨y, ⟨hya, hyt⟩, hynot⟩ := hne
  let F : Set ℝ := { s ∈ Set.Icc a t | h s ≤ y }
  have hF_ne : F.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, le_of_lt hya⟩
  have hF_bdd : BddAbove F := ⟨t, fun s hs => hs.1.2⟩
  let s1 : ℝ := sSup F
  have hF_closed : IsClosed F :=
    hcont_h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hs1_mem : s1 ∈ F := hF_closed.csSup_mem hF_ne hF_bdd
  have hs1_eq : h s1 = y := by
    apply le_antisymm hs1_mem.2
    by_contra hlt1
    push_neg at hlt1
    have hs1_lt : s1 < t := lt_of_le_of_ne hs1_mem.1.2 fun heq => by rw [heq] at hlt1; linarith
    have hc : ContinuousWithinAt h (Set.Icc s1 t) s1 :=
      (hcont_h.mono (Set.Icc_subset_Icc_left hs1_mem.1.1)).continuousWithinAt ⟨le_rfl, le_of_lt hs1_lt⟩
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ_pos, hδ⟩ := hc (y - h s1) (sub_pos.mpr hlt1)
    let s' := min t (s1 + δ / 2)
    have hs'_gt : s1 < s' := lt_min hs1_lt (by linarith)
    have hd := hδ ⟨le_of_lt hs'_gt, min_le_left _ _⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hs'_gt))]
      have : s' ≤ s1 + δ / 2 := min_le_right _ _
      linarith)
    rw [Real.dist_eq] at hd
    have hs'F : s' ∈ F := ⟨⟨le_trans hs1_mem.1.1 (le_of_lt hs'_gt), min_le_left _ _⟩, by linarith [(abs_lt.mp hd).2]⟩
    linarith [le_csSup hF_bdd hs'F]
  have hs1_lt_t : s1 < t := lt_of_le_of_ne hs1_mem.1.2 fun heq => by rw [heq] at hs1_eq; linarith
  have hs1_notS : s1 ∉ S := fun hS1 => hynot ⟨s1, ⟨hS1, hs1_mem.1.1, hs1_lt_t⟩, hs1_eq⟩
  obtain ⟨d1, hd1_le, hd1g⟩ := hderiv s1 ⟨hs1_mem.1.1, lt_of_lt_of_le hs1_lt_t ht.2⟩ hs1_notS
  have hd1h : HasDerivWithinAt h (d1 - ε) (Set.Ici s1) s1 :=
    hd1g.sub (((hasDerivWithinAt_id s1 (Set.Ici s1)).sub_const a).const_mul ε |>.congr_deriv (by ring))
  have hslope1 : Filter.Tendsto (slope h s1) (nhdsWithin s1 (Set.Ioi s1)) (nhds (d1 - ε)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
      (hd1h.mono Set.Ioi_subset_Ici_self)
  have hev1 : ∀ᶠ s in nhdsWithin s1 (Set.Ioi s1), h s < y := by
    filter_upwards [hslope1.eventually (gt_mem_nhds (by linarith : d1 - ε < 0)), self_mem_nhdsWithin]
      with s hs hsgt
    simp only [slope_def_field, hs1_eq] at hs
    have hsp : 0 < s - s1 := sub_pos.mpr hsgt
    have := mul_lt_mul_of_pos_right hs hsp
    have hsimp : (h s - y) / (s - s1) * (s - s1) = h s - y := div_mul_cancel₀ _ (ne_of_gt hsp)
    linarith
  have hev1_lt : ∀ᶠ s in nhdsWithin s1 (Set.Ioi s1), s < t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs1_lt_t)
  have hself : ∀ᶠ s in nhdsWithin s1 (Set.Ioi s1), s1 < s := self_mem_nhdsWithin
  have hall : ∀ᶠ s in nhdsWithin s1 (Set.Ioi s1), s < t ∧ s1 < s ∧ h s < y :=
    hev1_lt.and (hself.and hev1)
  obtain ⟨s', hs'_lt, hs'_gt, hs'_hy⟩ := hall.exists
  have hs'F : s' ∈ F := ⟨⟨le_trans hs1_mem.1.1 (le_of_lt hs'_gt), le_of_lt hs'_lt⟩, le_of_lt hs'_hy⟩
  linarith [le_csSup hF_bdd hs'F]

private lemma antitoneOn_of_right_deriv_nonpos {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ico a b, ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt g d (Set.Ici t) t) :
    ∀ t ∈ Set.Icc a b, g t ≤ g a :=
  antitoneOn_of_right_deriv_nonpos_countable Set.countable_empty hcont fun t ht _ => hderiv t ht

private lemma countable_neg_crossings {f : ℝ → ℝ} {f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Ico a b, HasDerivWithinAt f (f' t) (Set.Ici t) t)
    (hcont : ContinuousOn f (Set.Icc a b)) :
    { t ∈ Set.Ico a b | f t = 0 ∧ f' t < 0 }.Countable := by
  let S := { t ∈ Set.Ico a b | f t = 0 ∧ f' t < 0 }
  have hright : ∀ t ∈ S, ∃ δ > 0, ∀ s, t < s → s < t + δ → f s < 0 := by
    intro t ⟨ht, hft, hfp⟩
    have hslope : Filter.Tendsto (slope f t) (nhdsWithin t (Set.Ioi t)) (nhds (f' t)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
        ((hf t ht).mono Set.Ioi_subset_Ici_self)
    have hev_r : ∀ᶠ s in nhdsWithin t (Set.Ioi t), f s < 0 := by
      filter_upwards [hslope.eventually (gt_mem_nhds hfp), self_mem_nhdsWithin] with s hs hst
      simp only [slope_def_field, hft, sub_zero] at hs
      have hsp : 0 < s - t := sub_pos.mpr hst
      have := mul_lt_mul_of_pos_right hs hsp
      have hsimp : f s / (s - t) * (s - t) = f s := div_mul_cancel₀ _ (ne_of_gt hsp)
      linarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_r
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_r
    refine ⟨δ, hδ_pos, fun s h1 h2 => hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]; linarith) h1⟩
  choose δ hδ_pos hδ_neg using hright
  have hq : ∀ t : S, ∃ q : ℚ, t.1 < (q : ℝ) ∧ (q : ℝ) < t.1 + δ t.1 t.2 :=
    fun t => exists_rat_btwn (by linarith [hδ_pos t.1 t.2])
  choose q hq_gt hq_lt using hq
  have hinj : Function.Injective q := by
    intro t1 t2 hqeq
    by_contra hne
    have hval_ne : t1.1 ≠ t2.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hlt2 : t2.1 < t1.1 + δ t1.1 t1.2 := by linarith [hq_lt t1, hq_gt t2, congrArg (fun r : ℚ => (r : ℝ)) hqeq]
      have hfneg := hδ_neg t1.1 t1.2 t2.1 hlt hlt2
      linarith [t2.2.2.1]
    · have hlt1 : t1.1 < t2.1 + δ t2.1 t2.2 := by linarith [hq_lt t2, hq_gt t1, congrArg (fun r : ℚ => (r : ℝ)) hqeq]
      have hfneg := hδ_neg t2.1 t2.2 t1.1 hgt hlt1
      linarith [t1.2.2.1]
  haveI : Countable S := hinj.countable
  exact Set.to_countable S

-- Clean proof of vecNorm_sub_le_of_deriv_exp using smooth perturbation sqrt(vecNormSq + eps^2)
private lemma vecNorm_sub_le_of_deriv_exp_clean {d : ℕ} {f f' : ℝ → Fin d → ℝ} {t A lam : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hlam : 0 < lam)
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Ici 0) s)
    (hbd : ∀ s ∈ Set.Icc 0 t, vecNorm (f' s) ≤ A * Real.exp (-lam * s)) :
    vecNorm (fun k => f t k - f 0 k) ≤ A / lam := by
  have hε : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (vecNormSq (fun k => f t k - f 0 k) + ε ^ 2) ≤ ε + A / lam := by
    intro ε hε_pos
    let g : ℝ → ℝ := fun s =>
      Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) -
        (A / lam) * (1 - Real.exp (-lam * s))
    have hcont_g : ContinuousOn g (Set.Icc 0 t) := by
      have hf_cont : ∀ k : Fin d, ContinuousOn (fun s => f s k) (Set.Icc 0 t) := fun k s hs =>
        ((hasDerivWithinAt_pi.mp (hf s hs)) k).continuousWithinAt.mono Set.Icc_subset_Ici_self
      have hsq_cont : ContinuousOn (fun s => vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) (Set.Icc 0 t) :=
        (contOn_sum Finset.univ fun k _ => ((hf_cont k).sub continuousOn_const).pow 2).add continuousOn_const
      exact (Real.continuous_sqrt.comp_continuousOn hsq_cont).sub
        ((continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).continuousOn)
    have hderiv_g : ∀ s ∈ Set.Ico 0 t,
        ∃ d0 : ℝ, d0 ≤ 0 ∧ HasDerivWithinAt g d0 (Set.Ici s) s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc 0 t := ⟨hs.1, le_of_lt hs.2⟩
      have hfs : HasDerivWithinAt f (f' s) (Set.Ici s) s :=
        (hf s hsIcc).mono (Set.Ici_subset_Ici.mpr hs.1)
      have hsub : ∀ k : Fin d, HasDerivWithinAt (fun τ => f τ k - f 0 k) (f' s k) (Set.Ici s) s :=
        fun k => ((hasDerivWithinAt_pi.mp hfs) k).sub_const (f 0 k)
      have hsq : HasDerivWithinAt (fun τ => vecNormSq (fun k => f τ k - f 0 k) + ε ^ 2)
          (2 * vecDot (fun k => f s k - f 0 k) (f' s)) (Set.Ici s) s := by
        unfold vecNormSq vecDot
        refine ((hd_sum Finset.univ fun k _ => (hsub k).pow 2).add_const (ε ^ 2)).congr_deriv ?_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      have hpos_sq : 0 < vecNormSq (fun k => f s k - f 0 k) + ε ^ 2 := by
        linarith [vecNormSq_nonneg (fun k => f s k - f 0 k), sq_pos_of_pos hε_pos]
      have hsqrt_d : HasDerivWithinAt (fun τ => Real.sqrt (vecNormSq (fun k => f τ k - f 0 k) + ε ^ 2))
          (vecDot (fun k => f s k - f 0 k) (f' s) /
            Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2)) (Set.Ici s) s :=
        (hsq.sqrt (ne_of_gt hpos_sq)).congr_deriv (by field_simp)
      have hB_d : HasDerivWithinAt (fun τ => (A / lam) * (1 - Real.exp (-lam * τ)))
          (A * Real.exp (-lam * s)) (Set.Ici s) s := by
        have h1 : HasDerivWithinAt (fun τ => -lam * τ) (-lam) (Set.Ici s) s :=
          ((hasDerivWithinAt_id s (Set.Ici s)).const_mul (-lam)).congr_deriv (by ring)
        have h2 := ((hasDerivWithinAt_const s (Set.Ici s) (1 : ℝ)).sub h1.exp).const_mul (A / lam)
        refine h2.congr_deriv ?_
        field_simp; ring
      refine ⟨_, ?_, hsqrt_d.sub hB_d⟩
      have hden_pos : 0 < Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) :=
        Real.sqrt_pos.mpr hpos_sq
      have hcs : vecDot (fun k => f s k - f 0 k) (f' s) ≤
          vecNorm (fun k => f s k - f 0 k) * vecNorm (f' s) :=
        (le_abs_self _).trans (abs_vecDot_le _ _)
      have hle_den : vecNorm (fun k => f s k - f 0 k) ≤
          Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hnum : vecDot (fun k => f s k - f 0 k) (f' s) ≤
          Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) * (A * Real.exp (-lam * s)) :=
        hcs.trans (mul_le_mul hle_den (hbd s hsIcc) (vecNorm_nonneg _) (le_of_lt hden_pos))
      have hdiv : vecDot (fun k => f s k - f 0 k) (f' s) / Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) ≤ A * Real.exp (-lam * s) :=
        (div_le_iff₀ hden_pos).mpr (by linarith)
      linarith
    have hgt := antitoneOn_of_right_deriv_nonpos hcont_g hderiv_g t ⟨ht, le_rfl⟩
    have hg0 : g 0 = ε := by
      simp [g, vecNormSq, Real.sqrt_sq (le_of_lt hε_pos)]
    have hBt : (A / lam) * (1 - Real.exp (-lam * t)) ≤ A / lam := by
      have : 0 ≤ A / lam := div_nonneg hA (le_of_lt hlam)
      nlinarith [Real.exp_pos (-lam * t)]
    linarith
  by_contra hlt
  push_neg at hlt
  let ε := vecNorm (fun k => f t k - f 0 k) - A / lam
  have hε_pos : 0 < ε := sub_pos.mpr hlt
  have h := hε (ε / 2) (by linarith)
  have hle : vecNorm (fun k => f t k - f 0 k) ≤
      Real.sqrt (vecNormSq (fun k => f t k - f 0 k) + (ε / 2) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε / 2)])
  linarith

private lemma abs_sub_le_of_deriv_exp {f f' : ℝ → ℝ} {t A lam : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hlam : 0 < lam)
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Ici 0) s)
    (hbd : ∀ s ∈ Set.Icc 0 t, |f' s| ≤ A * Real.exp (-lam * s)) :
    |f t - f 0| ≤ A / lam := by
  have h := vecNorm_sub_le_of_deriv_exp_clean (d := 1)
    (f := fun s _ => f s) (f' := fun s _ => f' s) ht hA hlam
    (fun s hs => hasDerivWithinAt_pi.mpr fun _ => hf s hs)
    (fun s hs => by
      have heq : vecNorm (fun _ : Fin 1 => f' s) = |f' s| := by
        simp [vecNorm, vecNormSq, Real.sqrt_sq_eq_abs]
      rw [heq]; exact hbd s hs)
  have heq : vecNorm (fun _ : Fin 1 => f t - f 0) = |f t - f 0| := by
    simp [vecNorm, vecNormSq, Real.sqrt_sq_eq_abs]
  rwa [heq] at h

-- ============================================================================
-- Helper: Proof of corrected Lemma 3.3 (with factor 2) and good-event GF proof
-- ============================================================================

private lemma gf_loss_decay_of_subgrad {n d m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (a : Fin m → ℝ)
    (W0 : Fin m → Fin d → ℝ) (W : ℝ → Fin m → Fin d → ℝ) (lam0 t : ℝ)
    (hlam : 0 < lam0) (ht : 0 ≤ t)
    (hode : IsGFTrans x y a W0 W)
    (hH_sub : ∀ s ∈ Set.Icc 0 t, ∀ g : Fin m → Fin n → ℝ,
      (∀ r i, (g r i = 0 ∨ g r i = 1) ∧ (vecDot (W s r) (x i) ≠ 0 → g r i = reluInd (vecDot (W s r) (x i)))) →
      ∀ v : Fin n → ℝ,
        (lam0 / 2) * vecNormSq v ≤
          ∑ i : Fin n, ∑ j : Fin n, v i * v j *
            ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
              ∑ r : Fin m, (a r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j)))) :
    vecNormSq (fun i => y i - nnPred (W t) a (x i)) ≤
      Real.exp (-lam0 * t) * vecNormSq (fun i => y i - nnPred W0 a (x i)) := by
  let L : ℝ → ℝ := fun s =>
    Real.exp (lam0 * s) * vecNormSq (fun i => y i - nnPred (W s) a (x i))
  have hcont_W : ∀ r k, ContinuousOn (fun s => W s r k) (Set.Icc 0 t) := fun r k s hs =>
    ((hasDerivWithinAt_pi.mp (hode.2 s hs.1 r)) k).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hcont_u : ∀ i, ContinuousOn (fun s => nnPred (W s) a (x i)) (Set.Icc 0 t) := fun i => by
    unfold nnPred vecDot
    exact continuousOn_const.mul (contOn_sum Finset.univ fun r _ =>
      continuousOn_const.mul (continuous_max.comp_continuousOn
        ((contOn_sum Finset.univ fun k _ => (hcont_W r k).mul continuousOn_const).prodMk continuousOn_const)))
  have hcont_L : ContinuousOn L (Set.Icc 0 t) := by
    unfold L vecNormSq
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (contOn_sum Finset.univ fun i _ => (continuousOn_const.sub (hcont_u i)).pow 2)
  have hderiv_L : ∀ s ∈ Set.Ico 0 t, ∃ d0 : ℝ, d0 ≤ 0 ∧ HasDerivWithinAt L d0 (Set.Ici s) s := by
    intro s hs
    have hsIcc : s ∈ Set.Icc 0 t := ⟨hs.1, le_of_lt hs.2⟩
    have hdot_d : ∀ r i, HasDerivWithinAt (fun τ => vecDot (W τ r) (x i))
        (vecDot (fun k => -gradW x y a (W s) r k) (x i)) (Set.Ici s) s := fun r i => by
      unfold vecDot
      exact hd_sum Finset.univ fun k _ =>
        (((hasDerivWithinAt_pi.mp (hode.2 s hs.1 r)) k).mono (Set.Ici_subset_Ici.mpr hs.1)).mul_const (x i k)
    have hrelu_g : ∀ r i, ∃ g : ℝ, (g = 0 ∨ g = 1) ∧
        (vecDot (W s r) (x i) ≠ 0 → g = reluInd (vecDot (W s r) (x i))) ∧
        HasDerivWithinAt (fun τ => relu (vecDot (W τ r) (x i)))
          (g * vecDot (fun k => -gradW x y a (W s) r k) (x i)) (Set.Ici s) s :=
      fun r i => hasDerivWithinAt_relu_comp (hdot_d r i)
    choose g hg01 hgne hgd using hrelu_g
    have hu_d : ∀ i : Fin n, HasDerivWithinAt (fun τ => nnPred (W τ) a (x i))
        (∑ j : Fin n, (y j - nnPred (W s) a (x j)) *
          ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
            ∑ r : Fin m, (a r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j)))) (Set.Ici s) s := by
      intro i
      have hraw := (hd_sum Finset.univ fun r _ =>
        (hgd r i).const_mul (a r)).const_mul (Real.sqrt (m : ℝ))⁻¹
      refine hraw.congr_deriv ?_
      have hsq_m : (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
      calc (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a r * (g r i * vecDot (fun k => -gradW x y a (W s) r k) (x i))
          = (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, ∑ j : Fin n,
              (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) a (x j)) *
                ((a r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j))) * vecDot (x i) (x j)) := by
            congr 1; apply Finset.sum_congr rfl; intro r _
            have hinner : vecDot (fun k => -gradW x y a (W s) r k) (x i) =
                ∑ j : Fin n, (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) a (x j)) * a r *
                  reluInd (vecDot (W s r) (x j)) * vecDot (x i) (x j)) := by
              change ∑ k : Fin d, -gradW x y a (W s) r k * x i k = _
              unfold gradW
              simp_rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              change _ = (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) a (x j)) * a r *
                reluInd (vecDot (W s r) (x j)) * ∑ k : Fin d, x i k * x j k)
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _; ring
            rw [hinner, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = _ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _
            have hmul_s : (Real.sqrt (m : ℝ))⁻¹ * ((Real.sqrt (m : ℝ))⁻¹ *
                ((y j - nnPred (W s) a (x j)) *
                  ((a r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j))) * vecDot (x i) (x j))) =
                ((Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹) *
                ((y j - nnPred (W s) a (x j)) *
                  ((a r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j))) * vecDot (x i) (x j)) := by ring
            rw [hmul_s, hsq_m]; ring
    have hv_d : HasDerivWithinAt (fun τ => vecNormSq (fun i => y i - nnPred (W τ) a (x i)))
        (-2 * ∑ i : Fin n, ∑ j : Fin n, (y i - nnPred (W s) a (x i)) * (y j - nnPred (W s) a (x j)) *
          ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
            ∑ r : Fin m, (a r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j)))) (Set.Ici s) s := by
      unfold vecNormSq
      have hraw := hd_sum Finset.univ fun i _ =>
        ((hasDerivWithinAt_const s (Set.Ici s) (y i)).sub (hu_d i)).pow 2
      refine hraw.congr_deriv ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      change ↑2 * (y i - nnPred (W s) a (x i)) ^ (2 - 1) * (0 - _) = _
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hexp_d : HasDerivWithinAt (fun τ => Real.exp (lam0 * τ))
        (lam0 * Real.exp (lam0 * s)) (Set.Ici s) s := by
      have h1 : HasDerivWithinAt (fun τ => lam0 * τ) lam0 (Set.Ici s) s :=
        ((hasDerivWithinAt_id s (Set.Ici s)).const_mul lam0).congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    have hL_d := hexp_d.mul hv_d
    refine ⟨_, ?_, hL_d⟩
    have hquad := hH_sub s hsIcc g (fun r i => ⟨hg01 r i, hgne r i⟩) (fun i => y i - nnPred (W s) a (x i))
    have hexp_nn : 0 ≤ Real.exp (lam0 * s) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hle := antitoneOn_of_right_deriv_nonpos hcont_L hderiv_L t ⟨ht, le_rfl⟩
  simp only [L, mul_zero, Real.exp_zero, one_mul, hode.1] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-lam0 * t)))
  calc vecNormSq (fun i => y i - nnPred (W t) a (x i))
      = Real.exp (-lam0 * t) * (Real.exp (lam0 * t) * vecNormSq (fun i => y i - nnPred (W t) a (x i))) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-lam0 * t) * vecNormSq (fun i => y i - nnPred W0 a (x i)) := hmul

-- ============================================================================
-- Helper: Concentration for H(0) (Lemma 3.1) and flip-sum Markov bound
-- ============================================================================

private lemma gramMat_entry_conc {n d m : ℕ} (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i : Fin n, vecNormSq (x i) = 1)
    (i j : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    (wInitLaw m d).real { W0 | ε ≤ |gramMat x W0 i j - gramInf x i j| } ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
  let Z : Fin m → (Fin m → Fin d → ℝ) → ℝ := fun r W0 =>
    vecDot (x i) (x j) * (if 0 ≤ vecDot (W0 r) (x i) ∧ 0 ≤ vecDot (W0 r) (x j) then 1 else 0)
  let Zc : Fin m → (Fin m → Fin d → ℝ) → ℝ := fun r W0 => Z r W0 - gramInf x i j
  have hmeas_Z : ∀ r, Measurable (Z r) := fun r => by
    unfold Z
    refine measurable_const.mul (Measurable.ite ?_ measurable_const measurable_const)
    exact (measurableSet_le measurable_const ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r))).inter
      (measurableSet_le measurable_const ((measurable_vecDot_right (x j)).comp (measurable_pi_apply r)))
  have hmean : ∀ r, ∫ W0, Z r W0 ∂(wInitLaw m d) = gramInf x i j := fun r => by
    have hmp := measurePreserving_eval (fun _ : Fin m => stdGauss d) r
    unfold Z gramInf
    have hm1 : Measurable (fun w : Fin d → ℝ =>
        vecDot (x i) (x j) * (if 0 ≤ vecDot w (x i) ∧ 0 ≤ vecDot w (x j) then (1 : ℝ) else 0)) :=
      measurable_const.mul (Measurable.ite
        ((measurableSet_le measurable_const (measurable_vecDot_right (x i))).inter
          (measurableSet_le measurable_const (measurable_vecDot_right (x j))))
        measurable_const measurable_const)
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable hm1.aestronglyMeasurable).symm
  have habs_dot : |vecDot (x i) (x j)| ≤ 1 := by
    have h := abs_vecDot_le (x i) (x j)
    rw [vecNorm, hx i, Real.sqrt_one, vecNorm, hx j, Real.sqrt_one, mul_one] at h
    exact h
  have hsubG : ∀ r, HasSubgaussianMGF (Zc r) ((1 / 2 : ℝ≥0) ^ 2) (wInitLaw m d) := fun r => by
    have ha := min (vecDot (x i) (x j)) 0
    have hb := max (vecDot (x i) (x j)) 0
    have hmem : ∀ᵐ W0 ∂(wInitLaw m d), Z r W0 ∈ Set.Icc (min (vecDot (x i) (x j)) 0)
        (max (vecDot (x i) (x j)) 0) := ae_of_all _ fun W0 => by
      unfold Z
      split_ifs
      · simp [min_le_left, le_max_left]
      · simp [min_le_right, le_max_right]
    have h := hasSubgaussianMGF_of_mem_Icc (hmeas_Z r).aemeasurable hmem
    rw [hmean r] at h
    have hlen : ‖max (vecDot (x i) (x j)) 0 - min (vecDot (x i) (x j)) 0‖₊ ≤ 1 := by
      have : max (vecDot (x i) (x j)) 0 - min (vecDot (x i) (x j)) 0 = |vecDot (x i) (x j)| := by
        cases le_total (vecDot (x i) (x j)) 0 with
        | inl hle => simp [max_eq_right hle, min_eq_left hle, abs_of_nonpos hle]
        | inr hge => simp [max_eq_left hge, min_eq_right hge, abs_of_nonneg hge]
      rw [← NNReal.coe_le_coe]
      simpa [this] using habs_dot
    refine ⟨h.integrable_exp_mul, fun u => (h.mgf_le u).trans (Real.exp_le_exp.mpr ?_)⟩
    have hc_le : ((‖max (vecDot (x i) (x j)) 0 - min (vecDot (x i) (x j)) 0‖₊ / 2 : ℝ≥0) ^ 2 : ℝ) ≤
        ((1 / 2 : ℝ≥0) ^ 2 : ℝ) := by
      have h1 : ((‖max (vecDot (x i) (x j)) 0 - min (vecDot (x i) (x j)) 0‖₊ : ℝ)) ≤ 1 := by exact_mod_cast hlen
      have h0 : 0 ≤ (‖max (vecDot (x i) (x j)) 0 - min (vecDot (x i) (x j)) 0‖₊ : ℝ) := NNReal.coe_nonneg _
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (sq_nonneg u)) (by norm_num)
  have hindep : iIndepFun Zc (wInitLaw m d) := by
    have hbase : iIndepFun (fun r (W0 : Fin m → Fin d → ℝ) => W0 r) (wInitLaw m d) :=
      iIndepFun_pi (fun _ => aemeasurable_id)
    let φ : (Fin d → ℝ) → ℝ := fun w =>
      vecDot (x i) (x j) * (if 0 ≤ vecDot w (x i) ∧ 0 ≤ vecDot w (x j) then 1 else 0) - gramInf x i j
    have hφ : Measurable φ :=
      (measurable_const.mul (Measurable.ite
        ((measurableSet_le measurable_const (measurable_vecDot_right (x i))).inter
          (measurableSet_le measurable_const (measurable_vecDot_right (x j))))
        measurable_const measurable_const)).sub measurable_const
    exact hbase.comp (fun _ => φ) (fun _ => hφ)
  have hsum_eq : ∀ W0, gramMat x W0 i j - gramInf x i j =
      (m : ℝ)⁻¹ * ∑ r : Fin m, Zc r W0 := fun W0 => by
    unfold gramMat Zc Z
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)),
      one_mul]
    congr 1
    rw [mul_assoc, Finset.mul_sum]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmε : 0 ≤ (m : ℝ) * ε := mul_nonneg (le_of_lt hm_pos) hε
  have hpos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
    (c := fun _ : Fin m => (1 / 2 : ℝ≥0) ^ 2) (s := Finset.univ) (fun r _ => hsubG r) hmε
  have hneg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (hindep.comp (fun _ => Neg.neg) (fun _ => measurable_neg))
    (c := fun _ : Fin m => (1 / 2 : ℝ≥0) ^ 2) (s := Finset.univ) (fun r _ => (hsubG r).neg) hmε
  have hexp_eq : -((m : ℝ) * ε) ^ 2 / (2 * ((∑ _r : Fin m, ((1 / 2 : ℝ≥0) ^ 2)) : ℝ≥0)) =
      -2 * (m : ℝ) * ε ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp
  rw [hexp_eq] at hpos hneg
  have hsub : { W0 : Fin m → Fin d → ℝ | ε ≤ |gramMat x W0 i j - gramInf x i j| } ⊆
      { W0 | (m : ℝ) * ε ≤ ∑ r : Fin m, Zc r W0 } ∪
      { W0 | (m : ℝ) * ε ≤ ∑ r : Fin m, (-Zc r) W0 } := by
    intro W0 hW
    simp only [Set.mem_setOf_eq, Set.mem_union] at hW ⊢
    rw [hsum_eq W0] at hW
    have hmul : (m : ℝ) * ε ≤ |∑ r : Fin m, Zc r W0| := by
      have := mul_le_mul_of_nonneg_left hW (le_of_lt hm_pos)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hm_pos)),
        ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_pos), one_mul] at this
      exact this
    rcases le_abs.mp hmul with h | h
    · left; exact h
    · right; simp only [Pi.neg_apply, Finset.sum_neg_distrib]; exact h
  calc (wInitLaw m d).real { W0 | ε ≤ |gramMat x W0 i j - gramInf x i j| }
      ≤ (wInitLaw m d).real ({ W0 | (m : ℝ) * ε ≤ ∑ r : Fin m, Zc r W0 } ∪
          { W0 | (m : ℝ) * ε ≤ ∑ r : Fin m, (-Zc r) W0 }) := measureReal_mono hsub
    _ ≤ (wInitLaw m d).real { W0 | (m : ℝ) * ε ≤ ∑ r : Fin m, Zc r W0 } +
        (wInitLaw m d).real { W0 | (m : ℝ) * ε ≤ ∑ r : Fin m, (-Zc r) W0 } :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (m : ℝ) * ε ^ 2) + Real.exp (-2 * (m : ℝ) * ε ^ 2) := add_le_add hpos hneg
    _ = 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := by ring

-- Flip count sum: S(W0) = sum_{i,j} (1/m) sum_r (I(|W0_r . x_i| <= R) + I(|W0_r . x_j| <= R))
private noncomputable def flipSum {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W0 : Fin m → Fin d → ℝ) (R : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (m : ℝ)⁻¹ *
    ∑ r : Fin m, ((if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0) +
      (if |vecDot (W0 r) (x j)| ≤ R then (1 : ℝ) else 0))

private lemma flipSum_diag_def {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W0 : Fin m → Fin d → ℝ) (R : ℝ) :
    flipSum x W0 R = (2 * (n : ℝ) / (m : ℝ)) *
      ∑ i : Fin n, ∑ r : Fin m, if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0 := by
  unfold flipSum
  let F : Fin n → ℝ := fun i => ∑ r : Fin m, if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0
  have h1 : ∀ i j : Fin n, (m : ℝ)⁻¹ * ∑ r : Fin m,
      ((if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0) +
        (if |vecDot (W0 r) (x j)| ≤ R then (1 : ℝ) else 0)) = (m : ℝ)⁻¹ * (F i + F j) := by
    intro i j; rw [Finset.sum_add_distrib]
  simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

private lemma flipSum_nonneg {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W0 : Fin m → Fin d → ℝ) (R : ℝ) :
    0 ≤ flipSum x W0 R := by
  rw [flipSum_diag_def]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num

private lemma flipSum_integrable_and_exp {n d m : ℕ} (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i : Fin n, vecNormSq (x i) = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun W0 : Fin m → Fin d → ℝ => flipSum x W0 R) (wInitLaw m d) ∧
    ∫ W0, flipSum x W0 R ∂(wInitLaw m d) ≤ 4 * (n : ℝ) ^ 2 * R / Real.sqrt (2 * Real.pi) := by
  have hind_int : ∀ (i : Fin n) (r : Fin m),
      Integrable (fun W0 : Fin m → Fin d → ℝ => if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0)
        (wInitLaw m d) ∧
      ∫ W0, (if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0) ∂(wInitLaw m d) ≤
        2 * R / Real.sqrt (2 * Real.pi) := by
    intro i r
    let s : Set (Fin m → Fin d → ℝ) := { W0 | |vecDot (W0 r) (x i)| ≤ R }
    have hs_meas : MeasurableSet s :=
      measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs measurable_const
    have hfun : (fun W0 : Fin m → Fin d → ℝ => if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0) =
        Set.indicator s (fun _ => (1 : ℝ)) := by
      funext W0; simp [s, Set.indicator]
    rw [hfun]
    refine ⟨(integrable_const (1 : ℝ)).indicator hs_meas, ?_⟩
    rw [show (fun _ : Fin m → Fin d → ℝ => (1 : ℝ)) = 1 from rfl, integral_indicator_one hs_meas]
    have hmp := measurePreserving_eval (fun _ : Fin m => stdGauss d) r
    have hs_pre : s = (fun W0 : Fin m → Fin d → ℝ => W0 r) ⁻¹' { w | |vecDot w (x i)| ≤ R } := rfl
    have hsub_meas : MeasurableSet { w : Fin d → ℝ | |vecDot w (x i)| ≤ R } :=
      measurableSet_le (measurable_vecDot_right (x i)).abs measurable_const
    rw [hs_pre, Measure.real, ← Measure.map_apply hmp.measurable hsub_meas, show Measure.map (Function.eval r) (wInitLaw m d) = stdGauss d from hmp.map_eq]
    exact stdGauss_prob_abs_le (x i) (hx i) hR
  have hint : Integrable (fun W0 => flipSum x W0 R) (wInitLaw m d) := by
    have heq : (fun W0 => flipSum x W0 R) = fun W0 =>
        (2 * (n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ∑ r : Fin m,
          if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0 := funext fun W0 => flipSum_diag_def x W0 R
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun r _ => (hind_int i r).1).const_mul _
  refine ⟨hint, ?_⟩
  have heq : (fun W0 => flipSum x W0 R) = fun W0 =>
      (2 * (n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ∑ r : Fin m,
        if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0 := funext fun W0 => flipSum_diag_def x W0 R
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun r _ => (hind_int i r).1]
  have hsum_le : ∑ i : Fin n, ∫ W0, (∑ r : Fin m, if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0)
        ∂(wInitLaw m d) ≤ (n : ℝ) * (m : ℝ) * (2 * R / Real.sqrt (2 * Real.pi)) := by
    calc _ = ∑ i : Fin n, ∑ r : Fin m,
            ∫ W0, (if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0) ∂(wInitLaw m d) := by
          apply Finset.sum_congr rfl; intro i _
          exact integral_finsetSum Finset.univ fun r _ => (hind_int i r).1
      _ ≤ ∑ _i : Fin n, ∑ _r : Fin m, (2 * R / Real.sqrt (2 * Real.pi)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => (hind_int i r).2
      _ = (n : ℝ) * (m : ℝ) * (2 * R / Real.sqrt (2 * Real.pi)) := by
          simp [mul_assoc]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  calc (2 * (n : ℝ) / (m : ℝ)) * _
      ≤ (2 * (n : ℝ) / (m : ℝ)) * ((n : ℝ) * (m : ℝ) * (2 * R / Real.sqrt (2 * Real.pi))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * (n : ℝ) ^ 2 * R / Real.sqrt (2 * Real.pi) := by field_simp; ring

private lemma gram_diff_entry_le_flip {n d m : ℕ} (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i : Fin n, vecNormSq (x i) = 1)
    (W0 W' : Fin m → Fin d → ℝ) {R : ℝ}
    (hclose : ∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ R)
    (g : Fin m → Fin n → ℝ)
    (hg01 : ∀ r i, g r i = 0 ∨ g r i = 1)
    (hgne : ∀ r i, vecDot (W' r) (x i) ≠ 0 → g r i = reluInd (vecDot (W' r) (x i)))
    (i j : Fin n) :
    |(m : ℝ)⁻¹ * vecDot (x i) (x j) *
      ∑ r : Fin m, (g r i * reluInd (vecDot (W' r) (x j)) -
        reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j)))| ≤
      (m : ℝ)⁻¹ * ∑ r : Fin m,
        ((if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0) +
          (if |vecDot (W0 r) (x j)| ≤ R then (1 : ℝ) else 0)) := by
  have habs_dot : |vecDot (x i) (x j)| ≤ 1 := by
    have h := abs_vecDot_le (x i) (x j)
    rw [vecNorm, hx i, Real.sqrt_one, vecNorm, hx j, Real.sqrt_one, mul_one] at h
    exact h
  have hterm : ∀ r : Fin m,
      |g r i * reluInd (vecDot (W' r) (x j)) -
        reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j))| ≤
      (if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0) +
        (if |vecDot (W0 r) (x j)| ≤ R then (1 : ℝ) else 0) := by
    intro r
    have hno_flip : ∀ l : Fin n, R < |vecDot (W0 r) (x l)| →
        vecDot (W' r) (x l) ≠ 0 ∧ reluInd (vecDot (W' r) (x l)) = reluInd (vecDot (W0 r) (x l)) := by
      intro l hl
      have hdiff : |vecDot (W0 r) (x l) - vecDot (W' r) (x l)| ≤ R := by
        rw [← vecDot_sub_left]
        calc |vecDot (fun k => W0 r k - W' r k) (x l)|
            ≤ vecNorm (fun k => W0 r k - W' r k) * vecNorm (x l) := abs_vecDot_le _ _
          _ = vecNorm (fun k => W0 r k - W' r k) := by rw [show vecNorm (x l) = 1 by unfold vecNorm; rw [hx l, Real.sqrt_one], mul_one]
          _ ≤ R := hclose r
      rcases lt_abs.mp hl with hp | hn
      · have hR_nn : 0 ≤ R := (vecNorm_nonneg (fun k => W0 r k - W' r k)).trans (hclose r)
        have hwp : 0 < vecDot (W' r) (x l) := by linarith [(abs_le.mp hdiff).2]
        have h0p : 0 < vecDot (W0 r) (x l) := by linarith
        exact ⟨ne_of_gt hwp, by simp [reluInd, le_of_lt hwp, le_of_lt h0p]⟩
      · have hR_nn : 0 ≤ R := (vecNorm_nonneg (fun k => W0 r k - W' r k)).trans (hclose r)
        have hwn : vecDot (W' r) (x l) < 0 := by linarith [(abs_le.mp hdiff).1]
        have h0n : vecDot (W0 r) (x l) < 0 := by linarith
        exact ⟨ne_of_lt hwn, by simp [reluInd, not_le_of_gt hwn, not_le_of_gt h0n]⟩
    by_cases hi : |vecDot (W0 r) (x i)| ≤ R
    · have ha := hg01 r i
      have hb := reluInd_bounds (vecDot (W' r) (x j))
      have hc := reluInd_bounds (vecDot (W0 r) (x i))
      have hd := reluInd_bounds (vecDot (W0 r) (x j))
      have h1 : 0 ≤ g r i * reluInd (vecDot (W' r) (x j)) ∧
          g r i * reluInd (vecDot (W' r) (x j)) ≤ 1 := by
        rcases ha with h_z | h1'
        · simp [h_z]
        · simp [h1', hb.1, hb.2]
      have h2 : 0 ≤ reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j)) ∧
          reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j)) ≤ 1 :=
        ⟨mul_nonneg hc.1 hd.1, by nlinarith⟩
      have hbd1 : |g r i * reluInd (vecDot (W' r) (x j)) -
          reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j))| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [hi, ite_true]
      split_ifs <;> linarith
    · by_cases hj : |vecDot (W0 r) (x j)| ≤ R
      · have ha := hg01 r i
        have hb := reluInd_bounds (vecDot (W' r) (x j))
        have hc := reluInd_bounds (vecDot (W0 r) (x i))
        have hd := reluInd_bounds (vecDot (W0 r) (x j))
        have h1 : 0 ≤ g r i * reluInd (vecDot (W' r) (x j)) ∧
            g r i * reluInd (vecDot (W' r) (x j)) ≤ 1 := by
          rcases ha with h_z | h1'
          · simp [h_z]
          · simp [h1', hb.1, hb.2]
        have h2 : 0 ≤ reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j)) ∧
            reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j)) ≤ 1 :=
          ⟨mul_nonneg hc.1 hd.1, by nlinarith⟩
        have hbd1 : |g r i * reluInd (vecDot (W' r) (x j)) -
            reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j))| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        simp only [hj, ite_true]
        split_ifs <;> linarith
      · have ⟨hne_i, heq_i⟩ := hno_flip i (lt_of_not_ge hi)
        have ⟨_, heq_j⟩ := hno_flip j (lt_of_not_ge hj)
        rw [hgne r i hne_i, heq_i, heq_j, sub_self, abs_zero]
        simp [hi, hj]
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  calc (m : ℝ)⁻¹ * |vecDot (x i) (x j)| * _
      ≤ (m : ℝ)⁻¹ * 1 * ∑ r : Fin m,
          |g r i * reluInd (vecDot (W' r) (x j)) -
            reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j))| := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left habs_dot (inv_nonneg.mpr (Nat.cast_nonneg m)))
          (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
    _ ≤ (m : ℝ)⁻¹ * ∑ r : Fin m,
          ((if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0) +
            (if |vecDot (W0 r) (x j)| ≤ R then (1 : ℝ) else 0)) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hterm r)
          (inv_nonneg.mpr (Nat.cast_nonneg m))

private lemma gramMat_sub_opNorm_le_flipSum {n d m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i : Fin n, vecNormSq (x i) = 1)
    (W0 W' : Fin m → Fin d → ℝ) {R : ℝ}
    (hclose : ∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ R) :
    matOpNorm (gramMat x W' - gramMat x W0) ≤ flipSum x W0 R := by
  refine (matOpNorm_le_sum_abs hn _).trans ?_
  unfold flipSum
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  have h := gram_diff_entry_le_flip hm x hx W0 W' hclose
    (fun r l => reluInd (vecDot (W' r) (x l)))
    (fun r l => by unfold reluInd; split_ifs <;> simp)
    (fun _ _ _ => rfl) i j
  have heq : (gramMat x W' - gramMat x W0) i j =
      (m : ℝ)⁻¹ * vecDot (x i) (x j) *
        ∑ r : Fin m, (reluInd (vecDot (W' r) (x i)) * reluInd (vecDot (W' r) (x j)) -
          reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j))) := by
    change gramMat x W' i j - gramMat x W0 i j = _
    unfold gramMat
    rw [Finset.sum_sub_distrib, mul_sub]
    congr 1 <;> (congr 1; apply Finset.sum_congr rfl; intro r _; unfold reluInd; split_ifs <;> simp_all)
  rw [heq]
  exact h

private lemma gramMatJoint_sub_opNorm_le_flipSum {n d m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i : Fin n, vecNormSq (x i) = 1)
    (W0 W' : Fin m → Fin d → ℝ) (a0 a' : Fin m → ℝ) {R Ra : ℝ}
    (ha0 : ∀ r : Fin m, a0 r = -1 ∨ a0 r = 1)
    (hcloseW : ∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ R)
    (hcloseA : ∀ r : Fin m, |a' r - a0 r| ≤ Ra)
    (g : Fin m → Fin n → ℝ)
    (hg01 : ∀ r i, g r i = 0 ∨ g r i = 1)
    (hgne : ∀ r i, vecDot (W' r) (x i) ≠ 0 → g r i = reluInd (vecDot (W' r) (x i))) :
    let Hsub : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (m : ℝ)⁻¹ * vecDot (x i) (x j) *
        ∑ r : Fin m, (a' r) ^ 2 * g r i * reluInd (vecDot (W' r) (x j))
    matOpNorm (Hsub - gramMatJoint x W0 a0) ≤
      flipSum x W0 R + (n : ℝ) * (2 * Ra + Ra ^ 2) := by
  intro Hsub
  let Hmid : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (m : ℝ)⁻¹ * vecDot (x i) (x j) *
      ∑ r : Fin m, g r i * reluInd (vecDot (W' r) (x j))
  have h1 : matOpNorm (Hmid - gramMatJoint x W0 a0) ≤ flipSum x W0 R := by
    refine (matOpNorm_le_sum_abs hn _).trans ?_
    unfold flipSum
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have h := gram_diff_entry_le_flip hm x hx W0 W' hcloseW g hg01 hgne i j
    have heq : (Hmid - gramMatJoint x W0 a0) i j =
        (m : ℝ)⁻¹ * vecDot (x i) (x j) *
          ∑ r : Fin m, (g r i * reluInd (vecDot (W' r) (x j)) -
            reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j))) := by
      change Hmid i j - gramMatJoint x W0 a0 i j = _
      unfold Hmid gramMatJoint
      have ha1 : ∀ r : Fin m, (a0 r) ^ 2 = 1 := fun r => by rcases ha0 r with h | h <;> ((try dsimp only at h); rw [h]; norm_num)
      simp_rw [ha1, one_mul]
      rw [Finset.sum_sub_distrib, mul_sub]
      congr 1; congr 1; apply Finset.sum_congr rfl; intro r _; unfold reluInd; split_ifs <;> simp_all
    rw [heq]; exact h
  have h2 : matOpNorm (Hsub - Hmid) ≤ (n : ℝ) * (2 * Ra + Ra ^ 2) := by
    have hentry : ∀ i j : Fin n, |(Hsub - Hmid) i j| ≤ 2 * Ra + Ra ^ 2 := by
      intro i j
      have habs_dot : |vecDot (x i) (x j)| ≤ 1 := by
        have h := abs_vecDot_le (x i) (x j)
        rw [vecNorm, hx i, Real.sqrt_one, vecNorm, hx j, Real.sqrt_one, mul_one] at h
        exact h
      have heq : (Hsub - Hmid) i j = (m : ℝ)⁻¹ * vecDot (x i) (x j) *
          ∑ r : Fin m, ((a' r) ^ 2 - 1) * (g r i * reluInd (vecDot (W' r) (x j))) := by
        change Hsub i j - Hmid i j = _
        unfold Hsub Hmid
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro r _; ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
      have hterm : ∀ r : Fin m,
          |((a' r) ^ 2 - 1) * (g r i * reluInd (vecDot (W' r) (x j)))| ≤ 2 * Ra + Ra ^ 2 := by
        intro r
        have hRa_nn : 0 ≤ Ra := (abs_nonneg _).trans (hcloseA r)
        have ha_sq : |(a' r) ^ 2 - 1| ≤ 2 * Ra + Ra ^ 2 := by
          have ha_sq0 : (a0 r) ^ 2 = 1 := by rcases ha0 r with h | h <;> norm_num [h]
          have hf1 : (a' r) ^ 2 - 1 = (a' r - a0 r) * (a' r - a0 r + 2 * a0 r) := by
            rw [← ha_sq0]; ring
          rw [hf1, abs_mul]
          have h2a0 : |2 * a0 r| = 2 := by rcases ha0 r with h | h <;> norm_num [h]
          calc |a' r - a0 r| * |a' r - a0 r + 2 * a0 r|
              ≤ |a' r - a0 r| * (|a' r - a0 r| + |2 * a0 r|) :=
                mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
            _ = |a' r - a0 r| * (|a' r - a0 r| + 2) := by rw [h2a0]
            _ ≤ Ra * (Ra + 2) := by
                have hr := hcloseA r; nlinarith [abs_nonneg (a' r - a0 r)]
            _ = 2 * Ra + Ra ^ 2 := by ring
        have hg_le : |g r i * reluInd (vecDot (W' r) (x j))| ≤ 1 := by
          have hb := reluInd_bounds (vecDot (W' r) (x j))
          rcases hg01 r i with h0 | h1'
          · simp [h0]
          · simp [h1', abs_of_nonneg hb.1, hb.2]
        rw [abs_mul]
        calc |(a' r) ^ 2 - 1| * |g r i * reluInd (vecDot (W' r) (x j))|
            ≤ (2 * Ra + Ra ^ 2) * 1 := mul_le_mul ha_sq hg_le (abs_nonneg _) (by nlinarith)
          _ = 2 * Ra + Ra ^ 2 := mul_one _
      calc (m : ℝ)⁻¹ * |vecDot (x i) (x j)| * _
          ≤ (m : ℝ)⁻¹ * 1 * ∑ r : Fin m,
              |((a' r) ^ 2 - 1) * (g r i * reluInd (vecDot (W' r) (x j)))| :=
            mul_le_mul (mul_le_mul_of_nonneg_left habs_dot (inv_nonneg.mpr (Nat.cast_nonneg m)))
              (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ _r : Fin m, (2 * Ra + Ra ^ 2) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hterm r)
              (inv_nonneg.mpr (Nat.cast_nonneg m))
        _ = 2 * Ra + Ra ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)]
    refine (matOpNorm_le_frob hn _).trans ?_
    have hRa_nn : 0 ≤ 2 * Ra + Ra ^ 2 := by
      let r0 : Fin m := ⟨0, hm⟩
      have : 0 ≤ Ra := (abs_nonneg _).trans (hcloseA r0)
      nlinarith
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Nat.cast_nonneg n) hRa_nn, ?_⟩
    calc ∑ i : Fin n, ∑ j : Fin n, ((Hsub - Hmid) i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * Ra + Ra ^ 2) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          have he := hentry i j
          nlinarith [sq_abs ((Hsub - Hmid) i j), abs_nonneg ((Hsub - Hmid) i j)]
      _ = ((n : ℝ) * (2 * Ra + Ra ^ 2)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsplit : Hsub - gramMatJoint x W0 a0 = (Hsub - Hmid) + (Hmid - gramMatJoint x W0 a0) := by
    ext i j; simp
  rw [hsplit]
  exact (matOpNorm_add_le hn _ _).trans (by linarith)

-- ============================================================================
-- Helper: Proof of Lemma 3.1 (reused by claim_3, claim_2, claim_7, claim_8)
-- ============================================================================

private lemma lemma_H0_close {n d m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hx : ∀ i : Fin n, vecNormSq (x i) = 1) (hlam : 0 < minEig (gramInf x))
    (hm_ge : (m : ℝ) ≥ 24 * ((n : ℝ) ^ 2 / (minEig (gramInf x)) ^ 2) * Real.log ((n : ℝ) / δ)) :
    (wInitLaw m d).real { W0 |
      matOpNorm (gramMat x W0 - gramInf x) ≤ minEig (gramInf x) / 4 ∧
      minEig (gramMat x W0) ≥ 3 * minEig (gramInf x) / 4 } ≥ 1 - δ := by
  let lam0 := minEig (gramInf x)
  let ε := lam0 / (4 * (n : ℝ))
  have hε : 0 ≤ ε := by positivity
  let bad : Set (Fin m → Fin d → ℝ) :=
    ⋃ i : Fin n, ⋃ j : Fin n, { W0 | ε ≤ |gramMat x W0 i j - gramInf x i j| }
  have hbad_meas : MeasurableSet bad := by
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
    have hm_ent : Measurable (fun W0 : Fin m → Fin d → ℝ => gramMat x W0 i j) := by
      unfold gramMat
      exact measurable_const.mul (meas_sum Finset.univ fun r _ =>
        Measurable.ite
          ((measurableSet_le measurable_const ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r))).inter
            (measurableSet_le measurable_const ((measurable_vecDot_right (x j)).comp (measurable_pi_apply r))))
          measurable_const measurable_const)
    exact measurableSet_le measurable_const (hm_ent.sub measurable_const).abs
  have hbad_prob : (wInitLaw m d).real bad ≤ δ := by
    calc (wInitLaw m d).real bad
        ≤ ∑ i : Fin n, (wInitLaw m d).real (⋃ j : Fin n, { W0 | ε ≤ |gramMat x W0 i j - gramInf x i j| }) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (wInitLaw m d).real { W0 | ε ≤ |gramMat x W0 i j - gramInf x i j| } :=
          Finset.sum_le_sum fun i _ => measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * Real.exp (-2 * (m : ℝ) * ε ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => gramMat_entry_conc hm x hx i j hε
      _ = 2 * (n : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := by simp; ring
      _ ≤ δ := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hlog_le : Real.log (2 * (n : ℝ) ^ 2 / δ) ≤ 3 * Real.log ((n : ℝ) / δ) := by
            have hcmp : 2 * (n : ℝ) ^ 2 / δ ≤ ((n : ℝ) / δ) ^ 3 := by
              have hinv : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
              calc 2 * (n : ℝ) ^ 2 / δ = (2 : ℝ) * (n : ℝ) ^ 2 * (1 / δ) := by ring
                _ ≤ (1 / δ) * (n : ℝ) ^ 2 * (1 / δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (sq_nonneg (n : ℝ))) (by positivity)
                _ ≤ (n : ℝ) ^ 3 / δ ^ 3 := by
                    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_of_ge_one hn1 (by omega)
                    have h2 : (1 / δ) ^ 2 ≤ (1 / δ) ^ 3 := pow_le_pow_of_ge_one (by rw [le_div_iff₀ hδ0]; linarith) (by omega)
                    calc (1 / δ) * (n : ℝ) ^ 2 * (1 / δ) = (n : ℝ) ^ 2 * (1 / δ) ^ 2 := by ring
                      _ ≤ (n : ℝ) ^ 3 * (1 / δ) ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
                      _ = (n : ℝ) ^ 3 / δ ^ 3 := by ring
                _ = ((n : ℝ) / δ) ^ 3 := by ring
            calc Real.log (2 * (n : ℝ) ^ 2 / δ)
                ≤ Real.log (((n : ℝ) / δ) ^ 3) := Real.log_le_log (by positivity) hcmp
              _ = 3 * Real.log ((n : ℝ) / δ) := by rw [Real.log_pow]; norm_num
          have hexp_bound : 2 * (m : ℝ) * ε ^ 2 ≥ Real.log (2 * (n : ℝ) ^ 2 / δ) := by
            have hcalc : 2 * (m : ℝ) * ε ^ 2 = (m : ℝ) * (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by
              simp only [ε]; field_simp; ring
            rw [hcalc]
            have h1 : 3 * Real.log ((n : ℝ) / δ) ≤ (m : ℝ) * (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by
              have hfac_pos : 0 < lam0 ^ 2 / (8 * (n : ℝ) ^ 2) := by positivity
              have := mul_le_mul_of_nonneg_right hm_ge (le_of_lt hfac_pos)
              calc 3 * Real.log ((n : ℝ) / δ)
                  = 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / δ) *
                      (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam; field_simp [hlam_ne, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]; ring
                _ ≤ (m : ℝ) * (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := this
            exact hlog_le.trans h1
          have he : Real.exp (-2 * (m : ℝ) * ε ^ 2) ≤ δ / (2 * (n : ℝ) ^ 2) := by
            have h := Real.exp_le_exp.mpr (by linarith : -2 * (m : ℝ) * ε ^ 2 ≤ -Real.log (2 * (n : ℝ) ^ 2 / δ))
            rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h
          calc 2 * (n : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2)
              ≤ 2 * (n : ℝ) ^ 2 * (δ / (2 * (n : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left he (by positivity)
            _ = δ := by field_simp
  have hsub : badᶜ ⊆ { W0 |
      matOpNorm (gramMat x W0 - gramInf x) ≤ lam0 / 4 ∧
      minEig (gramMat x W0) ≥ 3 * lam0 / 4 } := by
    intro W0 hW0
    have hent : ∀ i j : Fin n, |gramMat x W0 i j - gramInf x i j| ≤ ε := fun i j => by
      by_contra hgt; push_neg at hgt
      exact hW0 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, le_of_lt hgt⟩⟩)
    have hfrob : matOpNorm (gramMat x W0 - gramInf x) ≤ lam0 / 4 := by
      refine (matOpNorm_le_frob hn _).trans ?_
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc ∑ i : Fin n, ∑ j : Fin n, ((gramMat x W0 - gramInf x) i j) ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro j _
            have h := hent i j
            change (gramMat x W0 i j - gramInf x i j) ^ 2 ≤ ε ^ 2
            rw [← sq_abs (gramMat x W0 i j - gramInf x i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = (n : ℝ) ^ 2 * ε ^ 2 := by simp; ring
        _ = (lam0 / 4) ^ 2 := by simp only [ε]; field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    refine ⟨hfrob, ?_⟩
    have hweyl := minEig_sub_ge hn (gramInf x) (gramMat x W0)
    linarith
  calc (wInitLaw m d).real _ ≥ (wInitLaw m d).real badᶜ := measureReal_mono hsub
    _ = 1 - (wInitLaw m d).real bad := by rw [measureReal_compl hbad_meas, probReal_univ]
    _ ≥ 1 - δ := by linarith

-- ============================================================================
-- Helper: Real vector subspace non-union lemma (for Lemma A.1)
-- ============================================================================

private lemma not_subset_biUnion_proper_subspaces {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} (s : Finset ι) (W : ι → Submodule ℝ V)
    (hprop : ∀ j ∈ s, W j ≠ ⊤) :
    ¬ ((Set.univ : Set V) ⊆ ⋃ j ∈ s, (W j : Set V)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro h
    have := h (Set.mem_univ (0 : V))
    simp at this
  | insert a s ha ih =>
    intro hcov
    have ha_ne : W a ≠ ⊤ := hprop a (Finset.mem_insert_self a s)
    have hprev : ∃ v : V, v ∉ ⋃ j ∈ s, (W j : Set V) := by
      have hnot := ih (fun j hj => hprop j (Finset.mem_insert_of_mem hj))
      rw [Set.not_subset] at hnot
      obtain ⟨v, _, hv⟩ := hnot
      exact ⟨v, hv⟩
    obtain ⟨v, hv_not⟩ := hprev
    have hwa_ne : ∃ u : V, u ∉ W a := by
      by_contra hall; push_neg at hall
      exact ha_ne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨u, hu_not⟩ := hwa_ne
    by_cases hva : v ∈ W a
    · -- Consider line t ↦ v + t • u; for t ≠ 0 it is outside W a, and hits each W j (j ∈ s) at most once
      have hhit : ∀ j ∈ s, Set.Subsingleton { t : ℝ | v + t • u ∈ W j } := by
        intro j hj t1 ht1 t2 ht2
        by_contra hne
        have hd : (t1 - t2) • u ∈ W j := by
          have := (W j).sub_mem ht1 ht2
          have heq : (v + t1 • u) - (v + t2 • u) = (t1 - t2) • u := by module
          rwa [heq] at this
        have hu_j : u ∈ W j := by
          have := (W j).smul_mem (t1 - t2)⁻¹ hd
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hv_j : v ∈ W j := by
          have := (W j).sub_mem ht1 ((W j).smul_mem t1 hu_j)
          rwa [add_sub_cancel_right] at this
        exact hv_not (Set.mem_biUnion hj hv_j)
      let bad : Set ℝ := {0} ∪ ⋃ j ∈ s, { t : ℝ | v + t • u ∈ W j }
      have hfin : bad.Finite :=
        (Set.finite_singleton (0 : ℝ)).union (s.finite_toSet.biUnion fun j hj => (hhit j hj).finite)
      have hne_t : (Set.univ \ bad).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
        exact Set.infinite_univ (hfin.subset hemp)
      obtain ⟨t, _, ht_not⟩ := hne_t
      have ht0 : t ≠ 0 := fun h0 => ht_not (Or.inl h0)
      have hmem := hcov (Set.mem_univ (v + t • u))
      simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨j, rfl | hjs, hjmem⟩
      · have htu : t • u ∈ W j := by
          have := (W j).sub_mem hjmem hva
          rwa [add_sub_cancel_left] at this
        have : u ∈ W j := by
          have := (W j).smul_mem t⁻¹ htu
          rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
        exact hu_not this
      · exact ht_not (Or.inr (Set.mem_biUnion hjs hjmem))
    · have hmem := hcov (Set.mem_univ v)
      simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨j, rfl | hjs, hjmem⟩
      · exact hva hjmem
      · exact hv_not (Set.mem_biUnion hjs hjmem)

-- ============================================================================
-- Helper: Smooth ODE counterexample shared by claim_5 (Lemma 3.3) and claim_6 (Lemma 3.4)
-- n = 1, d = 1, m = 16, x_1 = 1, lam0 = 1/2, H(0) = 3/8 = 3/4*lam0, y = 1/4, R = 1/2
-- ============================================================================

private lemma ce_gramInf_eq :
    gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) = fun _ _ => (1 / 2 : ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  exact gramInf_diag _ 0 (by simp [vecNormSq])

private lemma ce_minEig_gramInf :
    minEig (gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))) = 1 / 2 := by
  rw [ce_gramInf_eq]
  apply le_antisymm
  · exact minEig_le_diag Nat.one_pos _ 0
  · refine (minEig_ge_iff Nat.one_pos (fun _ _ => (1 / 2 : ℝ)) (1 / 2)).mpr fun v => ?_
    simp [dotProduct, Matrix.mulVec, vecNormSq, sq]; linarith

private def ceA (r : Fin 16) : ℝ := if r.val % 2 = 0 then 1 else -1

private def ceW0 (r : Fin 16) (_ : Fin 1) : ℝ := if r.val < 6 then 1 else -1

private noncomputable def ceW (t : ℝ) (r : Fin 16) (_ : Fin 1) : ℝ :=
  if r.val < 6 then 1 + ceA r * ((1 / 6 : ℝ) * (1 - Real.exp (-(3 / 8 : ℝ) * t))) else -1

private lemma ceW_pos_sign (t : ℝ) (ht : 0 ≤ t) (r : Fin 16) :
    (r.val < 6 → 0 < ceW t r 0) ∧ (¬ r.val < 6 → ceW t r 0 < 0) := by
  have he : 0 < Real.exp (-(3 / 8 : ℝ) * t) ∧ Real.exp (-(3 / 8 : ℝ) * t) ≤ 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  constructor
  · intro hr
    simp only [ceW, hr, ite_true, ceA]
    split_ifs <;> linarith
  · intro hr
    simp only [ceW, hr, ite_false]; norm_num

private lemma ce_nnPred (t : ℝ) (ht : 0 ≤ t) :
    nnPred (ceW t) ceA (fun _ : Fin 1 => (1 : ℝ)) =
      (1 / 4 : ℝ) * (1 - Real.exp (-(3 / 8 : ℝ) * t)) := by
  unfold nnPred vecDot relu
  simp only [Fin.sum_univ_one, mul_one, show Real.sqrt (16 : ℝ) = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hterm : ∀ r : Fin 16,
      ceA r * max (ceW t r 0) 0 =
        if r.val < 6 then
          ceA r + (1 / 6 : ℝ) * (1 - Real.exp (-(3 / 8 : ℝ) * t))
        else 0 := by
    intro r
    by_cases hr : r.val < 6
    · have hp := (ceW_pos_sign t ht r).1 hr
      simp only [ceW, hr, ite_true] at hp ⊢
      rw [max_eq_left (le_of_lt hp)]
      have ha2 : (ceA r) ^ 2 = 1 := by unfold ceA; split_ifs <;> norm_num
      ring_nf
      rw [ha2]
      ring
    · have hn := (ceW_pos_sign t ht r).2 hr
      simp only [hr, ite_false, max_eq_right (le_of_lt hn), mul_zero]
  simp_rw [hterm]
  have hsum : ∑ r : Fin 16, (if r.val < 6 then
      ceA r + (1 / 6 : ℝ) * (1 - Real.exp (-(3 / 8 : ℝ) * t)) else 0) =
      1 - Real.exp (-(3 / 8 : ℝ) * t) := by
    have heq_f : ∀ r : Fin 16,
        (if r.val < 6 then ceA r + (1 / 6 : ℝ) * (1 - Real.exp (-(3 / 8 : ℝ) * t)) else 0) =
          (if r.val < 6 then ceA r else 0) +
          (if r.val < 6 then (1 / 6 : ℝ) * (1 - Real.exp (-(3 / 8 : ℝ) * t)) else 0) :=
      fun r => by split_ifs <;> ring
    simp_rw [heq_f, Finset.sum_add_distrib]
    have h0 : ∑ r : Fin 16, (if r.val < 6 then ceA r else 0) = 0 := by
      simp [ceA, Fin.sum_univ_succ]
    have h1 : ∑ r : Fin 16, (if r.val < 6 then (1 / 6 : ℝ) * (1 - Real.exp (-(3 / 8 : ℝ) * t)) else 0) =
        6 * ((1 / 6 : ℝ) * (1 - Real.exp (-(3 / 8 : ℝ) * t))) := by
      simp [Fin.sum_univ_succ]; ring
    rw [h0, h1]; ring
  rw [hsum]; ring

private lemma ce_isGFTrans :
    IsGFTrans (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ))
      ceA ceW0 ceW := by
  refine ⟨?_, ?_⟩
  · funext r k
    simp [ceW, ceW0]
  · intro t ht r
    rw [hasDerivWithinAt_pi]
    intro k; fin_cases k
    have hgrad : -gradW (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ))
        ceA (ceW t) r 0 =
        if r.val < 6 then ceA r * ((1 / 16 : ℝ) * Real.exp (-(3 / 8 : ℝ) * t)) else 0 := by
      unfold gradW reluInd vecDot
      simp only [Fin.sum_univ_one, mul_one, ce_nnPred t ht,
        show Real.sqrt (16 : ℝ) = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      by_cases hr : r.val < 6
      · have hp := (ceW_pos_sign t ht r).1 hr
        simp [hr, le_of_lt hp]; ring
      · have hn := (ceW_pos_sign t ht r).2 hr
        simp [hr, not_le_of_gt hn]
    have hk0 : (fun i : Fin 1 => i) ⟨0, Nat.one_pos⟩ = (0 : Fin 1) := rfl
    change HasDerivWithinAt (fun x => ceW x r 0) (-gradW (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ)) ceA (ceW t) r 0) (Set.Ici 0) t
    rw [hgrad]
    by_cases hr : r.val < 6
    · simp only [ceW, hr, ite_true]
      have h1 : HasDerivWithinAt (fun s : ℝ => -(3 / 8 : ℝ) * s) (-(3 / 8 : ℝ)) (Set.Ici 0) t :=
        ((hasDerivWithinAt_id t (Set.Ici 0)).const_mul (-(3 / 8 : ℝ))).congr_deriv (by ring)
      have h2 := (hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).add
        (((hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).sub h1.exp).const_mul (1 / 6 : ℝ) |>.const_mul (ceA r))
      exact h2.congr_deriv (by ring)
    · simp only [ceW, hr, ite_false]
      exact hasDerivWithinAt_const t (Set.Ici 0) (-1 : ℝ)

private lemma ce_gramMat_eq (W' : Fin 16 → Fin 1 → ℝ)
    (hsign : ∀ r : Fin 16, (r.val < 6 → 0 ≤ W' r 0) ∧ (¬ r.val < 6 → W' r 0 < 0)) :
    gramMat (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) W' = fun _ _ => (3 / 8 : ℝ) := by
  ext i j; fin_cases i; fin_cases j
  unfold gramMat vecDot
  simp only [Fin.sum_univ_one, mul_one]
  have hs : ∀ r : Fin 16, (if 0 ≤ W' r 0 ∧ 0 ≤ W' r 0 then (1 : ℝ) else 0) =
      if r.val < 6 then 1 else 0 := fun r => by
    by_cases hr : r.val < 6
    · simp [hr, (hsign r).1 hr]
    · simp [hr, not_le_of_gt ((hsign r).2 hr)]
  simp_rw [hs]
  have hc : ∑ r : Fin 16, (if r.val < 6 then (1 : ℝ) else 0) = 6 := by
    rw [show (∑ r : Fin 16, if r.val < 6 then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun r : Fin 16 => r.val < 6).card : ℝ) by simp]
    have : (Finset.univ.filter fun r : Fin 16 => r.val < 6).card = 6 := by decide
    rw [this]; norm_num
  rw [hc]; norm_num

private lemma ce_minEig_const (c : ℝ) :
    minEig (fun (_ _ : Fin 1) => c) = c := by
  apply le_antisymm
  · exact minEig_le_diag Nat.one_pos _ 0
  · refine (minEig_ge_iff Nat.one_pos (fun _ _ => c) c).mpr fun v => ?_
    simp [dotProduct, Matrix.mulVec, vecNormSq, sq]; linarith

private lemma ce_violation :
    let t := (8 / 3 : ℝ) * Real.log 8
    0 ≤ t ∧
    vecNorm (fun k => ceW t 0 k - ceW0 0 k) >
      Real.sqrt (1 : ℝ) * vecNorm (fun _ : Fin 1 =>
        (1 / 4 : ℝ) - nnPred ceW0 ceA (fun _ : Fin 1 => (1 : ℝ))) /
        (Real.sqrt (16 : ℝ) * minEig (gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))) := by
  intro t
  have ht_nn : 0 ≤ t := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨ht_nn, ?_⟩
  have hu0 : nnPred ceW0 ceA (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
    have := ce_nnPred 0 le_rfl
    have heq : ceW 0 = ceW0 := ce_isGFTrans.1
    rw [heq] at this
    simpa using this
  have hRHS : Real.sqrt (1 : ℝ) * vecNorm (fun _ : Fin 1 =>
      (1 / 4 : ℝ) - nnPred ceW0 ceA (fun _ : Fin 1 => (1 : ℝ))) /
      (Real.sqrt (16 : ℝ) * minEig (gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))) = 1 / 8 := by
    rw [hu0, ce_minEig_gramInf]
    simp only [vecNorm, vecNormSq, Fin.sum_univ_one, sub_zero, Real.sqrt_one, one_mul]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hLHS : vecNorm (fun k => ceW t 0 k - ceW0 0 k) = 7 / 48 := by
    have hexp : Real.exp (-(3 / 8 : ℝ) * t) = 1 / 8 := by
      simp only [t]
      rw [show -(3 / 8 : ℝ) * ((8 / 3 : ℝ) * Real.log 8) = -Real.log 8 by ring,
        Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    simp only [vecNorm, vecNormSq, Fin.sum_univ_one, ceW, ceW0, ceA, hexp,
      show (0 : Fin 16).val = 0 from rfl, show 0 < 6 by norm_num, show 0 % 2 = 0 by norm_num,
      ite_true]
    rw [show (1 + 1 * ((1 / 6 : ℝ) * (1 - 1 / 8)) - 1 : ℝ) = 7 / 48 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hLHS, hRHS]; norm_num

-- ============================================================================
-- Proofs and refutations for all 16 claims
-- ============================================================================

-- Claim 11 (Lemma A.1): D_i not contained in union of D_j (j != i)
theorem prove_claim_11 : claim_11 := by
  intro n d x _ _ hnp i hsub
  let Di : Submodule ℝ (Fin d → ℝ) :=
    { carrier := { w | vecDot w (x i) = 0 }
      add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; change vecDot (fun k => _ + _) _ = 0; rw [vecDot_add_left, ha, hb, add_zero]
      zero_mem' := by simp [vecDot]
      smul_mem' := fun c w hw => by
        simp only [Set.mem_setOf_eq] at hw ⊢
        change ∑ k : Fin d, (c * w k) * x i k = 0
        have : ∑ k : Fin d, (c * w k) * x i k = c * vecDot w (x i) := by
          unfold vecDot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [this, hw, mul_zero] }
  let W : Fin n → Submodule ℝ Di := fun j =>
    { carrier := { w : Di | vecDot w.1 (x j) = 0 }
      add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; change vecDot (fun k => _ + _) _ = 0; rw [vecDot_add_left, ha, hb, add_zero]
      zero_mem' := by simp [vecDot]
      smul_mem' := fun c w hw => by
        simp only [Set.mem_setOf_eq] at hw ⊢
        change ∑ k : Fin d, (c * w.1 k) * x j k = 0
        have : ∑ k : Fin d, (c * w.1 k) * x j k = c * vecDot w.1 (x j) := by
          unfold vecDot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [this, hw, mul_zero] }
  let s : Finset (Fin n) := Finset.univ.erase i
  have hprop : ∀ j ∈ s, W j ≠ ⊤ := by
    intro j hj htop
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hinc : ∀ w : Fin d → ℝ, vecDot w (x i) = 0 → vecDot w (x j) = 0 := fun w hw => by
      have : (⟨w, hw⟩ : Di) ∈ W j := by rw [htop]; trivial
      exact this
    -- Since ker(·, x_i) ⊆ ker(·, x_j), x_j is a scalar multiple of x_i
    by_cases hxi0 : x i = 0
    · exact hnp i j hji.symm 0 (by simp [hxi0])
    · have hnorm_pos : 0 < vecNormSq (x i) :=
        lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm (by rwa [ne_eq, vecNormSq_eq_zero_iff]))
      let c : ℝ := vecDot (x j) (x i) / vecNormSq (x i)
      let w : Fin d → ℝ := fun k => x j k - c * x i k
      have hwi : vecDot w (x i) = 0 := by
        rw [vecDot_sub_left]
        have hsc : vecDot (fun k => c * x i k) (x i) = c * vecNormSq (x i) := by
          unfold vecDot vecNormSq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [hsc]; simp only [c]; field_simp [ne_of_gt hnorm_pos]; ring
      have hwj : vecDot w (x j) = 0 := hinc w hwi
      have hwnorm : vecNormSq w = 0 := by
        rw [← vecDot_self, vecDot_comm]
        have : vecDot w w = vecDot w (x j) - c * vecDot w (x i) := by
          unfold vecDot; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _; simp [w]; ring
        rw [← vecDot_comm, this, hwj, hwi]; ring
      have hw0 : w = 0 := (vecNormSq_eq_zero_iff w).mp hwnorm
      have heq : x j = c • x i := by
        funext k
        have hk : w k = 0 := congrFun hw0 k
        simp only [w, sub_eq_zero] at hk
        exact hk
      exact hnp j i hji c heq
  have hcov : (Set.univ : Set Di) ⊆ ⋃ j ∈ s, (W j : Set Di) := by
    intro w _
    have hw := hsub w.2
    simp only [Set.mem_iUnion, exists_prop] at hw
    obtain ⟨j, hji, hjw⟩ := hw
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hjw
  exact not_subset_biUnion_proper_subspaces s W hprop hcov

-- Claim 1 (Theorem 3.1): non-parallel nonzero inputs imply minEig(H^inf) > 0
theorem prove_claim_1 : claim_1 := by
  intro n d x hn hd hnz hnp
  refine minEig_pos_of_posDef hn (gramInf x) fun v hv => ?_
  let φ : Fin n → (Fin d → ℝ) → Fin d → ℝ := fun i w k =>
    if 0 ≤ vecDot w (x i) then x i k else 0
  let F : (Fin d → ℝ) → Fin d → ℝ := fun w k => ∑ i : Fin n, v i * φ i w k
  have hmeas_φ : ∀ i k, Measurable (fun w : Fin d → ℝ => φ i w k) := fun i k =>
    Measurable.ite (measurableSet_le measurable_const (measurable_vecDot_right (x i)))
      measurable_const measurable_const
  have hquad : dotProduct v ((gramInf x).mulVec v) = ∫ w, vecNormSq (F w) ∂(stdGauss d) := by
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun w : Fin d → ℝ => v i * v j * vecDot (φ i w) (φ j w)) (stdGauss d) := fun i j => by
      have hm : Measurable (fun w : Fin d → ℝ => v i * v j * vecDot (φ i w) (φ j w)) :=
        measurable_const.mul (meas_sum Finset.univ fun k _ => (hmeas_φ i k).mul (hmeas_φ j k))
      refine (integrable_const (|v i * v j| * (vecNorm (x i) * vecNorm (x j)))).mono' hm.aestronglyMeasurable ?_
      refine ae_of_all _ fun w => ?_
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have : vecDot (φ i w) (φ j w) =
          vecDot (x i) (x j) * (if 0 ≤ vecDot w (x i) ∧ 0 ≤ vecDot w (x j) then 1 else 0) := by
        unfold φ
        by_cases hi : 0 ≤ vecDot w (x i) <;> by_cases hj : 0 ≤ vecDot w (x j) <;>
          simp only [hi, hj, and_self, and_false, false_and, ite_true, ite_false, mul_one, mul_zero] <;>
          (unfold vecDot; simp)
      rw [this, abs_mul]
      split_ifs
      · simpa using abs_vecDot_le (x i) (x j)
      · simp [mul_nonneg (vecNorm_nonneg (x i)) (vecNorm_nonneg (x j))]
    have hpt : ∀ w : Fin d → ℝ,
        vecNormSq (F w) = ∑ i : Fin n, ∑ j : Fin n, v i * v j * vecDot (φ i w) (φ j w) := by
      intro w
      unfold vecNormSq F vecDot
      calc ∑ k : Fin d, (∑ i : Fin n, v i * φ i w k) ^ 2
          = ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n, v i * v j * (φ i w k * φ j w k) := by
            apply Finset.sum_congr rfl; intro k _
            rw [sq, Finset.sum_mul_sum]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, v i * v j * (φ i w k * φ j w k) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
        _ = _ := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_ij i j]
    unfold dotProduct Matrix.mulVec gramInf
    apply Finset.sum_congr rfl; intro i _
    rw [integral_finsetSum Finset.univ fun j _ => hint_ij i j]
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [integral_const_mul]
    have heq_dot : ∀ w : Fin d → ℝ, vecDot (φ i w) (φ j w) =
        vecDot (x i) (x j) * (if 0 ≤ vecDot w (x i) ∧ 0 ≤ vecDot w (x j) then (1 : ℝ) else 0) := fun w => by
      unfold φ
      by_cases hi : 0 ≤ vecDot w (x i) <;> by_cases hj : 0 ≤ vecDot w (x j) <;>
        simp only [hi, hj, and_self, and_false, false_and, ite_true, ite_false, mul_one, mul_zero] <;>
        (unfold vecDot; simp)
    simp_rw [heq_dot, integral_const_mul]; ring
  rw [hquad]
  have hint_F : Integrable (fun w : Fin d → ℝ => vecNormSq (F w)) (stdGauss d) := by
    have hm_F : Measurable (fun w : Fin d → ℝ => vecNormSq (F w)) := by
      unfold vecNormSq F
      exact meas_sum Finset.univ fun k _ => (meas_sum Finset.univ fun i _ =>
        measurable_const.mul (hmeas_φ i k)).pow_const 2
    have hbd : ∀ w : Fin d → ℝ, vecNormSq (F w) ≤ (∑ i : Fin n, |v i| * vecNorm (x i)) ^ 2 := fun w => by
      rw [← vecNorm_sq]
      have h1 : vecNorm (F w) ≤ ∑ i : Fin n, |v i| * vecNorm (x i) := by
        calc vecNorm (F w) ≤ ∑ i : Fin n, vecNorm (fun k => v i * φ i w k) := vecNorm_sum_le _ _
          _ ≤ ∑ i : Fin n, |v i| * vecNorm (x i) := by
              apply Finset.sum_le_sum; intro i _
              rw [vecNorm_smul]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              unfold φ; by_cases hi : 0 ≤ vecDot w (x i) <;> simp [hi, vecNorm, vecNormSq]
      nlinarith [vecNorm_nonneg (F w)]
    exact (integrable_const _).mono' hm_F.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]; exact hbd w)
  have hnn : 0 ≤ ∫ w, vecNormSq (F w) ∂(stdGauss d) := integral_nonneg fun w => vecNormSq_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hae_gauss : ∀ᵐ w ∂(stdGauss d), vecNormSq (F w) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun w => vecNormSq_nonneg _) hint_F).mp hzero.symm
  -- stdGauss d has strictly positive density wrt volume, so volume << stdGauss d
  have hvol_ac : volume ≪ stdGauss d := volume_ac_stdGauss d
  have hae_vol : ∀ᵐ w ∂(volume : Measure (Fin d → ℝ)), F w = 0 := by
    filter_upwards [hvol_ac hae_gauss] with w hw
    exact (vecNormSq_eq_zero_iff (F w)).mp hw
  have hv_zero : ∀ i : Fin n, v i = 0 := by
    intro i
    have hno := prove_claim_11 n d x hn hd hnp i
    rw [Set.not_subset] at hno
    obtain ⟨z, hzi, hzj⟩ := hno
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, not_exists, not_and] at hzi hzj
    let U : Set (Fin d → ℝ) := ⋂ j : Fin n, ⋂ (_ : j ≠ i),
      if 0 < vecDot z (x j) then { w | 0 < vecDot w (x j) } else { w | vecDot w (x j) < 0 }
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => by
      have hc : Continuous (fun w : Fin d → ℝ => vecDot w (x j)) :=
        cont_sum Finset.univ fun k _ => (continuous_apply k).mul continuous_const
      split_ifs
      · exact isOpen_lt continuous_const hc
      · exact isOpen_lt hc continuous_const
    have hz_U : z ∈ U := by
      simp only [U, Set.mem_iInter]
      intro j hji
      split_ifs with hp
      · exact hp
      · exact lt_of_le_of_ne (le_of_not_gt hp) (hzj j hji)
    have hU_pos : IsOpen (U ∩ { w | 0 < vecDot w (x i) }) :=
      hU_open.inter (isOpen_lt continuous_const (cont_sum Finset.univ fun k _ =>
        (continuous_apply k).mul continuous_const))
    have hU_neg : IsOpen (U ∩ { w | vecDot w (x i) < 0 }) :=
      hU_open.inter (isOpen_lt (cont_sum Finset.univ fun k _ =>
        (continuous_apply k).mul continuous_const) continuous_const)
    have hne_pos : (U ∩ { w | 0 < vecDot w (x i) }).Nonempty := by
      obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hU_open z hz_U
      have hxn : 0 < vecNorm (x i) :=
        lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm (by rw [ne_eq, vecNorm_eq_zero_iff]; exact hnz i))
      let ε : ℝ := r / (2 * vecNorm (x i))
      let w : Fin d → ℝ := fun k => z k + ε * x i k
      refine ⟨w, hr ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
        intro k
        rw [Real.dist_eq]
        have hwk : w k - z k = ε * x i k := by simp [w]
        rw [hwk, abs_mul, abs_of_pos (by positivity : 0 < ε)]
        have hk_le : |x i k| ≤ vecNorm (x i) := by
          apply abs_le_of_sq_le_sq _ (vecNorm_nonneg _)
          rw [vecNorm_sq]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (x i j)) (Finset.mem_univ k)
        calc ε * |x i k| ≤ ε * vecNorm (x i) := mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = r / 2 := by simp only [ε]; field_simp
          _ < r := by linarith
      · rw [Set.mem_setOf_eq, vecDot_add_left, hzi, zero_add]
        have hsc : vecDot (fun k => ε * x i k) (x i) = ε * vecNormSq (x i) := by
          unfold vecDot vecNormSq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [hsc, ← vecNorm_sq]; positivity
    have hne_neg : (U ∩ { w | vecDot w (x i) < 0 }).Nonempty := by
      obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hU_open z hz_U
      have hxn : 0 < vecNorm (x i) :=
        lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm (by rw [ne_eq, vecNorm_eq_zero_iff]; exact hnz i))
      let ε : ℝ := r / (2 * vecNorm (x i))
      let w : Fin d → ℝ := fun k => z k - ε * x i k
      refine ⟨w, hr ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
        intro k
        rw [Real.dist_eq]
        have hwk : w k - z k = -(ε * x i k) := by simp [w]
        rw [hwk, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ε)]
        have hk_le : |x i k| ≤ vecNorm (x i) := by
          apply abs_le_of_sq_le_sq _ (vecNorm_nonneg _)
          rw [vecNorm_sq]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (x i j)) (Finset.mem_univ k)
        calc ε * |x i k| ≤ ε * vecNorm (x i) := mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = r / 2 := by simp only [ε]; field_simp
          _ < r := by linarith
      · rw [Set.mem_setOf_eq, vecDot_sub_left, hzi, zero_sub]
        have hsc : vecDot (fun k => ε * x i k) (x i) = ε * vecNormSq (x i) := by
          unfold vecDot vecNormSq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [hsc, ← vecNorm_sq]; linarith [show 0 < ε * vecNorm (x i) ^ 2 by positivity]
    have hpick : ∀ {S : Set (Fin d → ℝ)}, IsOpen S → S.Nonempty → ∃ w ∈ S, F w = 0 := by
      intro S hSo hSne
      by_contra hnone; push_neg at hnone
      have hsub : S ⊆ { w | F w ≠ 0 } := fun w hw => hnone w hw
      have h0 : volume { w : Fin d → ℝ | F w ≠ 0 } = 0 := ae_iff.mp hae_vol
      have hS0 : volume S = 0 := measure_mono_null hsub h0
      exact absurd hS0 (ne_of_gt (hSo.measure_pos volume hSne))
    obtain ⟨wp, ⟨hwpU, hwpi⟩, hFwp⟩ := hpick hU_pos hne_pos
    obtain ⟨wn, ⟨hwnU, hwni⟩, hFwn⟩ := hpick hU_neg hne_neg
    have hsame_j : ∀ j : Fin n, j ≠ i → ∀ k : Fin d, φ j wp k = φ j wn k := by
      intro j hji k
      have h1 := Set.mem_iInter.mp (Set.mem_iInter.mp hwpU j) hji
      have h2 := Set.mem_iInter.mp (Set.mem_iInter.mp hwnU j) hji
      by_cases hp : 0 < vecDot z (x j)
      · simp only [hp, ite_true, Set.mem_setOf_eq] at h1 h2
        simp [φ, le_of_lt h1, le_of_lt h2]
      · simp only [hp, ite_false, Set.mem_setOf_eq] at h1 h2
        simp [φ, not_le_of_gt h1, not_le_of_gt h2]
    have hvi_x : ∀ k : Fin d, v i * x i k = 0 := fun k => by
      have hp0 : F wp k = 0 := congrFun hFwp k
      have hn0 : F wn k = 0 := congrFun hFwn k
      have hdiff : F wp k - F wn k = 0 := by linarith
      have hsimp : F wp k - F wn k = ∑ j : Fin n, v j * (φ j wp k - φ j wn k) := by
        unfold F; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsimp, Finset.sum_eq_single i] at hdiff
      · simp only [φ, le_of_lt (Set.mem_setOf.mp hwpi), not_le_of_gt (Set.mem_setOf.mp hwni), ite_true, ite_false, sub_zero] at hdiff
        exact hdiff
      · intro j _ hji; simp [hsame_j j hji k]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hxi_ne : ∃ k : Fin d, x i k ≠ 0 := by
      by_contra hall; push_neg at hall; exact hnz i (funext hall)
    obtain ⟨k, hk⟩ := hxi_ne
    exact (mul_eq_zero.mp (hvi_x k)).resolve_right hk
  exact hv (funext hv_zero)

-- Claim 3 (Lemma 3.1): concentration of H(0) around H^inf
theorem prove_claim_3 : claim_3 :=
  ⟨24, by norm_num, fun n d m x δ hn _ hm hδ0 hδ1 hx hlam hm_ge =>
    lemma_H0_close hn hm x δ hδ0 hδ1 hx hlam hm_ge⟩

-- Claim 4 (Lemma 3.2): stability of H(W) under small weight perturbations
theorem prove_claim_4 : claim_4 := by
  refine ⟨Real.sqrt (2 * Real.pi) / 32, by positivity, ?_⟩
  intro n d m x δ hn _ hm hδ0 _ hx hlam
  let lam0 := minEig (gramInf x)
  let R := (Real.sqrt (2 * Real.pi) / 32) * δ * lam0 / (n : ℝ) ^ 2
  have hR_nn : 0 ≤ R := by positivity
  have ⟨hint, hexp⟩ := flipSum_integrable_and_exp hm x hx hR_nn
  have hmark := markov_prob_lt hint (ae_of_all _ fun W0 => flipSum_nonneg x W0 R)
    (by positivity : 0 < lam0 / 4) (δ := δ) (by
      have hcalc : 4 * (n : ℝ) ^ 2 * R / Real.sqrt (2 * Real.pi) / (lam0 / 4) = δ / 2 := by
        simp only [R]
        have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam
        field_simp [hlam_ne, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn), (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
        ring
      have hle : (∫ W0, flipSum x W0 R ∂(wInitLaw m d)) / (lam0 / 4) ≤
          4 * (n : ℝ) ^ 2 * R / Real.sqrt (2 * Real.pi) / (lam0 / 4) :=
        div_le_div_of_nonneg_right hexp (by positivity)
      linarith)
  refine hmark.trans (measureReal_mono ?_)
  intro W0 hW0 W' hclose
  have hop : matOpNorm (gramMat x W' - gramMat x W0) < lam0 / 4 :=
    (gramMat_sub_opNorm_le_flipSum hn hm x hx W0 W' hclose).trans_lt hW0
  refine ⟨hop, fun hH0 => ?_⟩
  have hweyl := minEig_sub_ge hn (gramMat x W0) (gramMat x W')
  linarith

-- Claim 5 (Lemma 3.3): REFUTED (missing factor of 2 in R')
theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  let t : ℝ := (8 / 3 : ℝ) * Real.log 8
  have ⟨ht_nn, hviol⟩ := ce_violation
  have hres := h 1 1 16 (fun _ _ => 1) (fun _ => 1 / 4) ceA ceW0 ceW t
    Nat.one_pos Nat.one_pos (by norm_num) ht_nn
    (fun _ => by simp [vecNormSq])
    (fun r => by unfold ceA; split_ifs <;> simp)
    (by rw [ce_minEig_gramInf]; norm_num)
    ce_isGFTrans
    (fun s hs _ => by
      have hgm := ce_gramMat_eq (ceW s) (fun r =>
        ⟨fun hr => le_of_lt ((ceW_pos_sign s hs r).1 hr), (ceW_pos_sign s hs r).2⟩)
      rw [hgm, ce_minEig_const, ce_minEig_gramInf]; norm_num)
  linarith [hres.2 0]

-- Claim 6 (Lemma 3.4): REFUTED (inherits missing factor of 2 in R' from Lemma 3.3)
theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  let t : ℝ := (8 / 3 : ℝ) * Real.log 8
  have ⟨ht_nn, hviol⟩ := ce_violation
  have hH0_eq : gramMat (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) ceW0 = fun _ _ => (3 / 8 : ℝ) :=
    ce_gramMat_eq ceW0 fun r => by
      unfold ceW0; constructor <;> intro hr <;> simp [hr]
  have hball : ∀ W' : Fin 16 → Fin 1 → ℝ,
      (∀ r : Fin 16, vecNorm (fun k => ceW0 r k - W' r k) ≤ (1 / 2 : ℝ)) →
      matOpNorm (gramMat (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) W' -
        gramMat (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) ceW0) <
        minEig (gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))) / 4 ∧
      minEig (gramMat (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) W') >
        minEig (gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))) / 2 := by
    intro W' hW'
    have hsign : ∀ r : Fin 16, (r.val < 6 → 0 ≤ W' r 0) ∧ (¬ r.val < 6 → W' r 0 < 0) := fun r => by
      have hd : |ceW0 r 0 - W' r 0| ≤ 1 / 2 := by
        have := hW' r
        simp only [vecNorm, vecNormSq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] at this
        exact this
      constructor
      · intro hr; simp [ceW0, hr] at hd; linarith [(abs_le.mp hd).2]
      · intro hr; simp [ceW0, hr] at hd; linarith [(abs_le.mp hd).1]
    have hsub0 : gramMat (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) W' -
        gramMat (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) ceW0 = 0 := by
      rw [ce_gramMat_eq W' hsign, hH0_eq]; ext i j; change (3 / 8 : ℝ) - 3 / 8 = 0; norm_num
    rw [hsub0, ce_gramMat_eq W' hsign, ce_minEig_const, ce_minEig_gramInf]
    refine ⟨?_, by norm_num⟩
    have h0 : matOpNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 0 := by
      simpa using matOpNorm_le_sum_abs Nat.one_pos (0 : Matrix (Fin 1) (Fin 1) ℝ)
    linarith
  have hR'_lt : Real.sqrt (1 : ℝ) * vecNorm (fun _ : Fin 1 =>
      (1 / 4 : ℝ) - nnPred ceW0 ceA (fun _ : Fin 1 => (1 : ℝ))) /
      (Real.sqrt (16 : ℝ) * minEig (gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))) < (1 / 2 : ℝ) := by
    have hu0 : nnPred ceW0 ceA (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
      have := ce_nnPred 0 le_rfl; rw [ce_isGFTrans.1] at this; simpa using this
    rw [hu0, ce_minEig_gramInf]
    simp only [vecNorm, vecNormSq, Fin.sum_univ_one, sub_zero, Real.sqrt_one, one_mul]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by norm_num)]; norm_num
  have hH0_close : matOpNorm (gramMat (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) ceW0 -
      gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))) ≤
      minEig (gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))) / 4 := by
    rw [hH0_eq, ce_minEig_gramInf, ce_gramInf_eq]
    refine (matOpNorm_le_sum_abs Nat.one_pos _).trans ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change |(3 / 8 : ℝ) - 1 / 2| ≤ 1 / 2 / 4
    norm_num
  have hres := h 1 1 16 (fun _ _ => 1) (fun _ => 1 / 4) ceA ceW0 ceW (1 / 2)
    Nat.one_pos Nat.one_pos (by norm_num) (by norm_num)
    (fun _ => by simp [vecNormSq])
    (fun r => by unfold ceA; split_ifs <;> simp)
    (by rw [ce_minEig_gramInf]; norm_num)
    hH0_close
    (by rw [hH0_eq, ce_minEig_const, ce_minEig_gramInf]; norm_num)
    hball
    ce_isGFTrans
    hR'_lt
    t ht_nn
  linarith [hres.2.1 0]

-- Claim 2 (Theorem 3.2, MAIN): linear convergence of gradient flow
theorem prove_claim_2 : claim_2 := by
  intro C hC
  let c : ℝ := max 256 (300000 * (C ^ 2 + 1) / (2 * Real.pi))
  refine ⟨c, by positivity, ?_⟩
  intro n d m x y δ hn hd hm hδ0 hδ1 hx hy hlam hm_ge
  let lam0 := minEig (gramInf x)
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let R : ℝ := Real.sqrt (2 * Real.pi) * lam0 * δ / (128 * (n : ℝ) ^ 2)
  have hR_pos : 0 < R := by positivity
  have hm_lem31 : (m : ℝ) ≥ 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) := by
    have hlog_le : Real.log ((n : ℝ) / (δ / 4)) ≤ 4 * (n : ℝ) / δ := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / (δ / 4) by positivity)
      have h2 : (n : ℝ) / (δ / 4) = 4 * (n : ℝ) / δ := by ring
      linarith
    have h2 : 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) ≤
        96 * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) := by
      have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 24 * ((n : ℝ) ^ 2 / lam0 ^ 2))
      have h3 : (n : ℝ) ^ 2 / lam0 ^ 2 * (4 * (n : ℝ) / δ) ≤
          4 * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) := by
        have hlam2 : lam0 ^ 2 ≤ 1 := by nlinarith
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
        have hn3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := pow_le_pow_of_ge_one hn1 (by omega)
        rw [show (n : ℝ) ^ 2 / lam0 ^ 2 * (4 * (n : ℝ) / δ) = 4 * ((n : ℝ) ^ 3 / (lam0 ^ 2 * δ)) by ring]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hden : lam0 ^ 4 * δ ^ 3 ≤ lam0 ^ 2 * δ :=
          mul_le_mul (by have : lam0 ^ 2 * lam0 ^ 2 ≤ lam0 ^ 2 * 1 := mul_le_mul_of_nonneg_left hlam2 (sq_nonneg lam0); linarith)
            (by have : δ * δ ^ 2 ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ2 (le_of_lt hδ0); linarith)
            (by positivity) (by positivity)
        exact div_le_div₀ (by positivity) hn3 (by positivity) hden
      linarith
    have hc_ge : 256 ≤ c := le_max_left _ _
    have hpos_rhs : 0 < (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) := by positivity
    calc 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4))
        ≤ 96 * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) := h2
      _ ≤ c * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) := by rw [mul_div_assoc]; nlinarith
      _ ≤ (m : ℝ) := hm_ge
  let B : ℝ := 4 * (n : ℝ) * (C ^ 2 + 1) / δ
  let G1 : Set (Fin m → Fin d → ℝ) :=
    ⋃ i : Fin n, ⋃ j : Fin n, { W0 | lam0 / (4 * (n : ℝ)) ≤ |gramMat x W0 i j - gramInf x i j| }
  let G2 : Set (Fin m → Fin d → ℝ) := { W0 | lam0 / 4 ≤ flipSum x W0 R }
  let G3 : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    { p | B ≤ vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) }
  let G4 : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    { p | ¬ (∀ r : Fin m, p.2 r = 1 ∨ p.2 r = -1) }
  have hmG1 : MeasurableSet G1 := measurable_gramMat_bad x (lam0 / (4 * (n : ℝ)))
  have hmG2 : MeasurableSet G2 := measurableSet_le measurable_const (by
    have : (fun W0 => flipSum x W0 R) = fun W0 => (2 * (n : ℝ) / (m : ℝ)) *
        ∑ i : Fin n, ∑ r : Fin m, if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0 :=
      funext fun W0 => flipSum_diag_def x W0 R
    rw [this]
    exact measurable_const.mul (meas_sum Finset.univ fun i _ => meas_sum Finset.univ fun r _ =>
      Measurable.ite (measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs
        measurable_const) measurable_const measurable_const))
  have hmG3 : MeasurableSet G3 := measurableSet_le measurable_const (measurable_initErrSq x y)
  have hmG4 : MeasurableSet G4 := by
    have heq : G4 = (⋂ r : Fin m, ({ p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) | p.2 r = 1 } ∪
        { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) | p.2 r = -1 }))ᶜ := by
      ext p; simp only [G4, Set.mem_compl_iff, Set.mem_iInter, Set.mem_union, Set.mem_setOf_eq]
    rw [heq]
    exact (MeasurableSet.iInter fun r : Fin m =>
      (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_snd) measurable_const).union
      (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_snd) measurable_const)).compl
  have hG1_prob : (wInitLaw m d).real G1 ≤ δ / 4 := by
    have hbad : (wInitLaw m d).real G1 ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2) :=
      (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ =>
          gramMat_entry_conc hm x hx i j (by positivity))).trans_eq (by simp; ring))
    refine hbad.trans ?_
    have hlog_le : Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)) ≤ 3 * Real.log ((n : ℝ) / (δ / 4)) := by
      have hcmp : 2 * (n : ℝ) ^ 2 / (δ / 4) ≤ ((n : ℝ) / (δ / 4)) ^ 3 := by
        have hinv : (2 : ℝ) ≤ 1 / (δ / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
        calc 2 * (n : ℝ) ^ 2 / (δ / 4) = 2 * (n : ℝ) ^ 2 * (1 / (δ / 4)) := by ring
          _ ≤ (n : ℝ) ^ 3 * (1 / (δ / 4)) ^ 3 := by
              have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_of_ge_one hn1 (by omega)
              have h2 : (1 / (δ / 4)) ^ 2 ≤ (1 / (δ / 4)) ^ 3 := pow_le_pow_of_ge_one (by linarith) (by omega)
              calc 2 * (n : ℝ) ^ 2 * (1 / (δ / 4))
                  ≤ (n : ℝ) ^ 2 * (1 / (δ / 4)) ^ 2 := by have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (sq_nonneg (n : ℝ))) (by positivity : 0 ≤ 1 / (δ / 4)); linarith
                _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((n : ℝ) / (δ / 4)) ^ 3 := by ring
      exact (Real.log_le_log (by positivity) hcmp).trans_eq (by rw [Real.log_pow]; norm_num)
    have hexp_ge : Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)) ≤ 2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 := by
      have hcalc : 2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 = (m : ℝ) * (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by
        field_simp; ring
      rw [hcalc]
      refine hlog_le.trans ?_
      have := mul_le_mul_of_nonneg_right hm_lem31 (by positivity : 0 ≤ lam0 ^ 2 / (8 * (n : ℝ) ^ 2))
      linarith [show 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) *
        (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) = 3 * Real.log ((n : ℝ) / (δ / 4)) by have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam; field_simp [hlam_ne, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]; ring]
    have he : Real.exp (-2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2) ≤ (δ / 4) / (2 * (n : ℝ) ^ 2) := by
      have := Real.exp_le_exp.mpr (by linarith : -2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 ≤
        -Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)))
      rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at this
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp)
  have hG2_prob : (wInitLaw m d).real G2 ≤ δ / 4 := by
    have ⟨hint, hexp⟩ := flipSum_integrable_and_exp hm x hx (le_of_lt hR_pos)
    have hcalc : 4 * (n : ℝ) ^ 2 * R / Real.sqrt (2 * Real.pi) / (lam0 / 4) = δ / 8 := by
      simp only [R]
      have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam
      field_simp [hlam_ne, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn), (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
      ring
    have := markov_real hint (ae_of_all _ fun W0 => flipSum_nonneg x W0 R) (by positivity : 0 < lam0 / 4)
    have hle := div_le_div_of_nonneg_right hexp (by positivity : 0 ≤ lam0 / 4)
    linarith
  have hG3_prob : (initLaw m d).real G3 ≤ δ / 4 := by
    have ⟨hexp, hint⟩ := initLaw_expected_sq_err_le hm x y C hC hx hy
    have hcalc : ((n : ℝ) * (C ^ 2 + 1)) / B = δ / 4 := by simp only [B]; field_simp [ne_of_gt hδ0, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    exact (markov_real hint (ae_of_all _ fun _ => vecNormSq_nonneg _) (by positivity : 0 < B)).trans
      ((div_le_div_of_nonneg_right hexp (by positivity : 0 ≤ B)).trans_eq hcalc)
  have hG4_prob : (initLaw m d).real G4 = 0 := by
    have hae : ∀ᵐ p ∂(initLaw m d), ∀ r : Fin m, p.2 r = 1 ∨ p.2 r = -1 :=
      (measurePreserving_snd (μ := wInitLaw m d) (ν := aInitLaw m)).quasiMeasurePreserving.ae (aInitLaw_ae m)
    have h0 : (initLaw m d) G4 = 0 := ae_iff.mp hae
    simp [Measure.real, h0]
  let BadAll : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    (Prod.fst ⁻¹' G1) ∪ (Prod.fst ⁻¹' G2) ∪ G3 ∪ G4
  have hmBadAll : MeasurableSet BadAll :=
    (((measurable_fst hmG1).union (measurable_fst hmG2)).union hmG3).union hmG4
  have hgood_prob : (initLaw m d).real BadAllᶜ ≥ 1 - δ := by
    have hmp : MeasurePreserving Prod.fst (initLaw m d) (wInitLaw m d) := measurePreserving_fst
    have h1 : (initLaw m d).real (Prod.fst ⁻¹' G1) ≤ δ / 4 := by
      rw [Measure.real, hmp.measure_preimage hmG1.nullMeasurableSet]; exact hG1_prob
    have h2 : (initLaw m d).real (Prod.fst ⁻¹' G2) ≤ δ / 4 := by
      rw [Measure.real, hmp.measure_preimage hmG2.nullMeasurableSet]; exact hG2_prob
    have hu := measureReal_union4_le (μ := initLaw m d) (Prod.fst ⁻¹' G1) (Prod.fst ⁻¹' G2) G3 G4
    rw [measureReal_compl hmBadAll, probReal_univ]; linarith
  refine hgood_prob.trans (measureReal_mono ?_)
  rintro ⟨W0, a0⟩ hp
  simp only [Set.mem_compl_iff, BadAll, Set.mem_union, Set.mem_preimage, not_or] at hp
  obtain ⟨⟨⟨hG1, hG2⟩, hG3⟩, hG4⟩ := hp
  have ha0 : ∀ r : Fin m, a0 r = 1 ∨ a0 r = -1 := by by_contra h; exact hG4 h
  have hflip : flipSum x W0 R < lam0 / 4 := lt_of_not_ge hG2
  have hu0_lt : vecNormSq (fun i => nnPred W0 a0 (x i) - y i) < B := lt_of_not_ge hG3
  have hH0 : minEig (gramMat x W0) ≥ 3 * lam0 / 4 := by
    have hfrob : matOpNorm (gramMat x W0 - gramInf x) ≤ lam0 / 4 := by
      refine (matOpNorm_le_frob hn _).trans ?_
      apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
      calc ∑ i : Fin n, ∑ j : Fin n, ((gramMat x W0 - gramInf x) i j) ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (lam0 / (4 * (n : ℝ))) ^ 2 := by
            apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
            have hlt : |gramMat x W0 i j - gramInf x i j| < lam0 / (4 * (n : ℝ)) := by
              by_contra hge; push_neg at hge
              exact hG1 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hge⟩⟩)
            change (gramMat x W0 i j - gramInf x i j) ^ 2 ≤ (lam0 / (4 * (n : ℝ))) ^ 2
            rw [← sq_abs (gramMat x W0 i j - gramInf x i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hlt) 2
        _ = (lam0 / 4) ^ 2 := by simp; field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    linarith [minEig_sub_ge hn (gramInf x) (gramMat x W0)]
  intro W hode t ht
  let R' : ℝ := 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) /
    (Real.sqrt (m : ℝ) * lam0)
  have hR'_lt : R' < R := by
    have hsq_u : vecNormSq (fun i => y i - nnPred W0 a0 (x i)) < B := by
      rw [show vecNormSq (fun i => y i - nnPred W0 a0 (x i)) =
          vecNormSq (fun i => nnPred W0 a0 (x i) - y i) by
        unfold vecNormSq; apply Finset.sum_congr rfl; intro i _; ring]
      exact hu0_lt
    have hsq_R' : R' ^ 2 < R ^ 2 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hR'_sq : R' ^ 2 = 4 * (n : ℝ) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) /
          ((m : ℝ) * lam0 ^ 2) := by
        simp only [R', div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
          Real.sq_sqrt (Nat.cast_nonneg m), vecNorm_sq]; ring
      rw [hR'_sq]
      have h1 : 4 * (n : ℝ) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) / ((m : ℝ) * lam0 ^ 2) <
          4 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq_u (by positivity)) (by positivity)
      have h2 : 4 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) ≤ R ^ 2 := by
        have hc_ge : 300000 * (C ^ 2 + 1) / (2 * Real.pi) ≤ c := le_max_right _ _
        have hR_sq : R ^ 2 = 2 * Real.pi * lam0 ^ 2 * δ ^ 2 / (128 ^ 2 * (n : ℝ) ^ 4) := by
          simp only [R, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]; ring
        rw [hR_sq, show 4 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) =
            16 * (n : ℝ) ^ 2 * (C ^ 2 + 1) / ((m : ℝ) * lam0 ^ 2 * δ) by simp only [B]; field_simp; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_low : (300000 * (C ^ 2 + 1) / (2 * Real.pi)) * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) ≤ (m : ℝ) := by
          have := mul_le_mul_of_nonneg_right hc_ge (by positivity : 0 ≤ (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3))
          linarith [show (300000 * (C ^ 2 + 1) / (2 * Real.pi)) * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) =
            (300000 * (C ^ 2 + 1) / (2 * Real.pi)) * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) by ring,
            show c * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) = c * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) by ring]
        have hmul := mul_le_mul_of_nonneg_right hm_low
          (by positivity : 0 ≤ 2 * Real.pi * lam0 ^ 4 * δ ^ 3)
        have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam
        have hsimp : (300000 * (C ^ 2 + 1) / (2 * Real.pi)) * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) *
            (2 * Real.pi * lam0 ^ 4 * δ ^ 3) = 300000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by
          field_simp [hlam_ne, ne_of_gt hδ0, ne_of_gt Real.pi_pos]
        rw [hsimp] at hmul
        have hle : 262144 * (C ^ 2 + 1) * (n : ℝ) ^ 6 ≤ 300000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by
          have : 0 ≤ (C ^ 2 + 1) * (n : ℝ) ^ 6 := by positivity
          linarith
        calc 16 * (n : ℝ) ^ 2 * (C ^ 2 + 1) * (128 ^ 2 * (n : ℝ) ^ 4)
            = 262144 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by ring
          _ ≤ 300000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := hle
          _ ≤ (m : ℝ) * (2 * Real.pi * lam0 ^ 4 * δ ^ 3) := hmul
          _ = 2 * Real.pi * lam0 ^ 2 * δ ^ 2 * ((m : ℝ) * lam0 ^ 2 * δ) := by ring
      linarith
    have hR'_nn : 0 ≤ R' :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hlam))
    nlinarith [sq_nonneg (R - R')]
  -- Now run continuity bootstrap on [0, ∞)
  have hsubgrad_ok : ∀ (W' : Fin m → Fin d → ℝ),
      (∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ R) →
      ∀ g : Fin m → Fin n → ℝ,
        (∀ r i, (g r i = 0 ∨ g r i = 1) ∧ (vecDot (W' r) (x i) ≠ 0 → g r i = reluInd (vecDot (W' r) (x i)))) →
        ∀ v : Fin n → ℝ,
          (lam0 / 2) * vecNormSq v ≤
            ∑ i : Fin n, ∑ j : Fin n, v i * v j *
              ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r : Fin m, (a0 r) ^ 2 * g r i * reluInd (vecDot (W' r) (x j))) := by
    intro W' hcl g hg v
    let Hsub : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (m : ℝ)⁻¹ * vecDot (x i) (x j) * ∑ r : Fin m, g r i * reluInd (vecDot (W' r) (x j))
    have ha1 : ∀ r : Fin m, (a0 r) ^ 2 = 1 := fun r => by rcases ha0 r with h | h <;> ((try dsimp only at h); rw [h]; norm_num)
    have hq_eq : (∑ i : Fin n, ∑ j : Fin n, v i * v j *
        ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
          ∑ r : Fin m, (a0 r) ^ 2 * g r i * reluInd (vecDot (W' r) (x j)))) =
        dotProduct v (Hsub.mulVec v) := by
      unfold dotProduct Matrix.mulVec Hsub
      apply Finset.sum_congr rfl; intro i _
      change _ = v i * ∑ j : Fin n, ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
        ∑ r : Fin m, g r i * reluInd (vecDot (W' r) (x j))) * v j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp_rw [ha1, one_mul]; ring
    rw [hq_eq]
    have hop : matOpNorm (Hsub - gramMat x W0) ≤ flipSum x W0 R := by
      refine (matOpNorm_le_sum_abs hn _).trans ?_
      unfold flipSum
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      have heq : (Hsub - gramMat x W0) i j =
          (m : ℝ)⁻¹ * vecDot (x i) (x j) *
            ∑ r : Fin m, (g r i * reluInd (vecDot (W' r) (x j)) -
              reluInd (vecDot (W0 r) (x i)) * reluInd (vecDot (W0 r) (x j))) := by
        change Hsub i j - gramMat x W0 i j = _
        unfold Hsub gramMat
        rw [Finset.sum_sub_distrib, mul_sub]
        congr 1; congr 1; apply Finset.sum_congr rfl; intro r _; unfold reluInd; split_ifs <;> simp_all
      rw [heq]
      exact gram_diff_entry_le_flip hm x hx W0 W' hcl g (fun r i => (hg r i).1) (fun r i => (hg r i).2) i j
    have hweyl := minEig_sub_ge hn (gramMat x W0) Hsub
    have hmin_ge : lam0 / 2 ≤ minEig Hsub := by linarith
    exact (minEig_ge_iff hn Hsub (lam0 / 2)).mp hmin_ge v
  have hall_close : ∀ s : ℝ, 0 ≤ s → ∀ r : Fin m, vecNorm (fun k => W0 r k - W s r k) ≤ R := by
    let Bad : Set ℝ := { s : ℝ | 0 ≤ s ∧ ∃ r : Fin m, R ≤ vecNorm (fun k => W0 r k - W s r k) }
    by_contra hnot; push_neg at hnot
    obtain ⟨sbad, hsbad_nn, rbad, hrbad⟩ := hnot
    have hBad_ne : Bad.Nonempty := ⟨sbad, hsbad_nn, rbad, le_of_lt hrbad⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun s hs => hs.1⟩
    let t0 : ℝ := sInf Bad
    have ht0_nn : 0 ≤ t0 := le_csInf hBad_ne fun s hs => hs.1
    have hcont_d : ∀ r : Fin m, ContinuousOn (fun s => vecNorm (fun k => W0 r k - W s r k)) (Set.Ici 0) :=
      fun r => Real.continuous_sqrt.comp_continuousOn (contOn_sum Finset.univ fun k _ =>
        (ContinuousOn.sub continuousOn_const (fun s hs => ((hasDerivWithinAt_pi.mp (hode.2 s hs r)) k).continuousWithinAt)).pow 2)
    have hBad_closed : IsClosed Bad := by
      have : Bad = ⋃ r : Fin m, { s : ℝ | 0 ≤ s ∧ R ≤ vecNorm (fun k => W0 r k - W s r k) } := by
        ext s; simp [Bad]
      rw [this]
      refine isClosed_iUnion_of_finite fun r => ?_
      have hc : ContinuousOn (fun s => vecNorm (fun k => W0 r k - W s r k)) (Set.Ici 0) := hcont_d r
      exact hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have ht0_mem : t0 ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have hle_t0 : ∀ s ∈ Set.Icc 0 t0, ∀ r : Fin m, vecNorm (fun k => W0 r k - W s r k) ≤ R := by
      intro s hs r
      by_cases hst : s = t0
      · subst hst
        by_cases ht00 : t0 = 0
        · rw [ht00, hode.1]; simp [vecNorm, vecNormSq, le_of_lt hR_pos]
        · have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_nn (Ne.symm ht00)
          have hc := (hcont_d r).continuousWithinAt ht0_nn
          have hseq : ∀ k0 : ℕ, vecNorm (fun k => W0 r k - W (max 0 (t0 - 1 / ((k0 : ℝ) + 1))) r k) ≤ R := by
            intro k0
            have hs_lt : max 0 (t0 - 1 / ((k0 : ℝ) + 1)) < t0 :=
              max_lt ht0_pos (sub_lt_self t0 (by positivity))
            by_contra hgt; push_neg at hgt
            linarith [csInf_le hBad_bdd ⟨le_max_left _ _, r, le_of_lt hgt⟩]
          have htend : Filter.Tendsto (fun k0 : ℕ => max 0 (t0 - 1 / ((k0 : ℝ) + 1))) Filter.atTop (nhdsWithin t0 (Set.Ici 0)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
              (Filter.Eventually.of_forall fun k0 => Set.mem_Ici.mpr (le_max_left 0 (t0 - 1 / ((k0 : ℝ) + 1))))
            have h1 : Filter.Tendsto (fun k0 : ℕ => t0 - 1 / ((k0 : ℝ) + 1)) Filter.atTop (nhds (t0 - 0)) :=
              (tendsto_const_nhds (x := t0)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            simpa [max_eq_left (le_of_lt ht0_pos)] using (h1.max (tendsto_const_nhds (x := (0 : ℝ)))).congr fun k0 => max_comm _ _
          exact le_of_tendsto (hc.tendsto.comp htend) (Filter.Eventually.of_forall hseq)
      · have hs_lt : s < t0 := lt_of_le_of_ne hs.2 hst
        by_contra hgt; push_neg at hgt
        linarith [csInf_le hBad_bdd ⟨hs.1, r, le_of_lt hgt⟩]
    have hloss_le : ∀ s ∈ Set.Icc 0 t0,
        vecNormSq (fun i => y i - nnPred (W s) a0 (x i)) ≤
          Real.exp (-lam0 * s) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) := fun s hs =>
      gf_loss_decay_of_subgrad hn hm x y a0 W0 W lam0 s hlam hs.1 hode
        (fun τ hτ g hg v => hsubgrad_ok (W τ) (hle_t0 τ ⟨hτ.1, hτ.2.trans hs.2⟩) g hg v)
    have hdrift : ∀ r : Fin m, vecNorm (fun k => W0 r k - W t0 r k) ≤ R' := by
      intro r
      have hsym : vecNorm (fun k => W0 r k - W t0 r k) = vecNorm (fun k => W t0 r k - W0 r k) := by
        unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro k _; ring
      rw [hsym]
      have hW0_eq : W0 = W 0 := hode.1.symm
      rw [show (fun k => W t0 r k - W0 r k) = fun k => W t0 r k - W 0 r k by simp [hW0_eq]]
      have hbd := vecNorm_sub_le_of_deriv_exp_clean (d := d) (f := fun s => W s r)
        (f' := fun s k => -gradW x y a0 (W s) r k)
        (A := Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ))
        (lam := lam0 / 2) ht0_nn (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)) (Real.sqrt_nonneg _)) (by linarith [hlam])
        (fun s hs => hode.2 s hs.1 r)
        (fun s hs => by
          have hneg : vecNorm (fun k => -gradW x y a0 (W s) r k) = vecNorm (gradW x y a0 (W s) r) := by
            unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro k _; ring
          rw [hneg]
          have hg := gradW_vecNorm_le hm x y a0 (W s) r hx
          have ha_abs : |a0 r| = 1 := by rcases ha0 r with h | h <;> simp [h]
          rw [ha_abs, one_mul] at hg
          have hsqrt_l : vecNorm (fun i => y i - nnPred (W s) a0 (x i)) ≤
              Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) := by
            have hl := hloss_le s hs
            have := Real.sqrt_le_sqrt hl
            rw [Real.sqrt_mul (le_of_lt (Real.exp_pos _)),
              show Real.exp (-lam0 * s) = (Real.exp (-(lam0 / 2) * s)) ^ 2 by
                rw [← Real.exp_nat_mul]; congr 1; ring,
              Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at this
            exact this
          exact hg.trans (by
            have h1 := mul_le_mul_of_nonneg_left hsqrt_l (Real.sqrt_nonneg (n : ℝ))
            have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg (m : ℝ))
            linarith [show Real.sqrt (n : ℝ) * (Real.exp (-(lam0 / 2) * s) *
                vecNorm (fun i => y i - nnPred W0 a0 (x i))) / Real.sqrt (m : ℝ) =
              Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ) *
                Real.exp (-(lam0 / 2) * s) by ring]))
      have heq_R' : (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ)) /
          (lam0 / 2) = R' := by simp only [R']; have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam; field_simp [hlam_ne, (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne']
      rwa [heq_R'] at hbd
    obtain ⟨_, r0, hr0⟩ := ht0_mem
    linarith [hdrift r0]
  have hfinal := gf_loss_decay_of_subgrad hn hm x y a0 W0 W lam0 t hlam ht hode
    (fun s hs g hg v => hsubgrad_ok (W s) (hall_close s hs.1) g hg v)
  have hsw : ∀ v : Fin n → ℝ,
      vecNormSq (fun i => nnPred (W t) a0 (x i) - y i) = vecNormSq (fun i => y i - nnPred (W t) a0 (x i)) :=
    fun _ => by unfold vecNormSq; apply Finset.sum_congr rfl; intro i _; ring
  have hsw0 : vecNormSq (fun i => nnPred W0 a0 (x i) - y i) = vecNormSq (fun i => y i - nnPred W0 a0 (x i)) := by
    unfold vecNormSq; apply Finset.sum_congr rfl; intro i _; ring
  rwa [hsw (fun _ => 0), hsw0]

-- Claim 9 (Corollary 4.1): weight deviation bound under GD linear convergence
theorem prove_claim_9 : claim_9 := by
  intro n d m k x y a W0 η _ _ hm hη hx ha hlam hηlam hcond r
  let lam0 := minEig (gramInf x)
  let q : ℝ := Real.sqrt (1 - η * lam0 / 2)
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt1 : q < 1 := by
    apply Real.sqrt_lt' (by norm_num) |>.mpr
    nlinarith
  have hstep : ∀ k' : ℕ, k' ≤ k →
      vecNorm (fun j => gdIter x y a η W0 (k' + 1) r j - gdIter x y a η W0 k' r j) ≤
        η * (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) / Real.sqrt (m : ℝ)) * q ^ k' := by
    intro k' hk'
    have hdiff : (fun j => gdIter x y a η W0 (k' + 1) r j - gdIter x y a η W0 k' r j) =
        fun j => (-η) * gradW x y a (gdIter x y a η W0 k') r j := by
      funext j; simp [gdIter, gdStep]
    rw [hdiff, vecNorm_smul, abs_neg, abs_of_pos hη]
    have hg := gradW_vecNorm_le hm x y a (gdIter x y a η W0 k') r hx
    have ha_abs : |a r| = 1 := by rcases ha r with h | h <;> simp [h]
    rw [ha_abs, one_mul] at hg
    have hc := hcond k' hk'
    have hsqrt := Real.sqrt_le_sqrt hc
    have hsq_pow : Real.sqrt ((1 - η * lam0 / 2) ^ k') = q ^ k' := by
      change Real.sqrt ((1 - η * lam0 / 2) ^ k') = (Real.sqrt (1 - η * lam0 / 2)) ^ k'
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - η * lam0 / 2) k',
        ← Real.rpow_mul (by linarith), ← Real.rpow_natCast ((1 - η * lam0 / 2) ^ (1 / 2 : ℝ)) k',
        ← Real.rpow_mul (by linarith)]
      congr 1; ring
    rw [Real.sqrt_mul (pow_nonneg (by linarith) k'), hsq_pow] at hsqrt
    have h1 : vecNorm (gradW x y a (gdIter x y a η W0 k') r) ≤
        Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) / Real.sqrt (m : ℝ) * q ^ k' := by
      refine hg.trans ?_
      have := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (n : ℝ))
      have h2 := div_le_div_of_nonneg_right this (Real.sqrt_nonneg (m : ℝ))
      exact h2.trans_eq (by unfold vecNorm q; ring)
    exact (mul_le_mul_of_nonneg_left h1 (le_of_lt hη)).trans_eq (by ring)
  have htel : ∀ s : ℕ, s ≤ k + 1 →
      vecNorm (fun j => gdIter x y a η W0 s r j - W0 r j) ≤
        (η * (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) / Real.sqrt (m : ℝ))) *
          ∑ k' ∈ Finset.range s, q ^ k' := by
    intro s
    induction s with
    | zero => intro _; simp [gdIter, vecNorm, vecNormSq]
    | succ s ih =>
      intro hs
      have htri := vecNorm_sub_triangle (gdIter x y a η W0 (s + 1) r) (gdIter x y a η W0 s r) (W0 r)
      have hih := ih (by omega)
      have hst := hstep s (by omega)
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hgeom : ∑ k' ∈ Finset.range (k + 1), q ^ k' ≤ 4 / (η * lam0) := by
    have hsum : (1 - q) * ∑ k' ∈ Finset.range (k + 1), q ^ k' = 1 - q ^ (k + 1) := by
      have := geom_sum_mul q (k + 1)
      linarith
    have hle1 : 1 - q ^ (k + 1) ≤ 1 := by linarith [pow_nonneg hq_nn (k + 1)]
    have h1q_ge : η * lam0 / 4 ≤ 1 - q := by
      have hq_sq : q ^ 2 = 1 - η * lam0 / 2 := Real.sq_sqrt (by linarith)
      nlinarith
    have h1 : ∑ k' ∈ Finset.range (k + 1), q ^ k' ≤ 1 / (1 - q) :=
      (le_div_iff₀' (by linarith)).mpr (by linarith)
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1q_ge |>.trans_eq (by ring))
  calc vecNorm (fun j => gdIter x y a η W0 (k + 1) r j - W0 r j)
      ≤ (η * (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) / Real.sqrt (m : ℝ))) *
          ∑ k' ∈ Finset.range (k + 1), q ^ k' := htel (k + 1) le_rfl
    _ ≤ (η * (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) / Real.sqrt (m : ℝ))) *
          (4 / (η * lam0)) := mul_le_mul_of_nonneg_left hgeom (mul_nonneg (le_of_lt hη) (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)) (Real.sqrt_nonneg _)))
    _ = 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a (x i)) /
          (Real.sqrt (m : ℝ) * lam0) := by field_simp

-- Claim 10 (Lemma 4.1): Markov bound on sum of |S_i^perp|
theorem prove_claim_10 : claim_10 := by
  refine ⟨1, by norm_num, ?_⟩
  intro n d m x R δ hn _ hm hR hδ0 _ hx
  let f : (Fin m → Fin d → ℝ) → ℝ := fun W0 =>
    ∑ i : Fin n, ∑ r : Fin m, if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0
  have hf_sub : ∀ W0 : Fin m → Fin d → ℝ,
      (∑ i : Fin n, ((badSet x W0 R i).card : ℝ)) ≤ f W0 := fun W0 => by
    unfold f badSet
    apply Finset.sum_le_sum; intro i _
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum; intro r _
    by_cases hfl : flipEvent (x i) W0 R r
    · have ⟨w, hw, hne⟩ := hfl
      have hle : |vecDot (W0 r) (x i)| ≤ R := by
        by_contra hgt; push_neg at hgt
        have hd : |vecDot (x i) w - vecDot (x i) (W0 r)| ≤ R := by
          rw [← vecDot_comm w (x i), ← vecDot_comm (W0 r) (x i), ← vecDot_sub_left]
          calc |vecDot (fun k => w k - W0 r k) (x i)|
              ≤ vecNorm (fun k => w k - W0 r k) * vecNorm (x i) := abs_vecDot_le _ _
            _ = vecNorm (fun k => w k - W0 r k) := by rw [vecNorm_eq_one_of_sq (hx i), mul_one]
            _ ≤ R := hw
        rw [vecDot_comm (W0 r) (x i)] at hgt
        rcases lt_abs.mp hgt with hp | hneg
        · have hwx : 0 ≤ vecDot (x i) w := by linarith [(abs_le.mp hd).1]
          exact hne (propext ⟨fun _ => hwx, fun _ => by linarith⟩)
        · have hwx : vecDot (x i) w < 0 := by linarith [(abs_le.mp hd).2]
          exact hne (propext ⟨fun h => absurd h (by linarith), fun h => absurd h (not_le_of_gt hwx)⟩)
      simp [hfl, hle]
    · simp [hfl]; split_ifs <;> norm_num
  by_cases hR0 : R = 0
  · subst hR0
    have hprob := (flipSum_integrable_and_exp hm x hx le_rfl)
    have hf0 : ∀ᵐ W0 ∂(wInitLaw m d), f W0 = 0 := by
      have h0 : ∫ W0, flipSum x W0 0 ∂(wInitLaw m d) = 0 :=
        le_antisymm (by simpa using hprob.2) (integral_nonneg fun W0 => flipSum_nonneg x W0 0)
      have hae := (integral_eq_zero_iff_of_nonneg (fun W0 => flipSum_nonneg x W0 0) hprob.1).mp h0
      filter_upwards [hae] with W0 hW0
      rw [flipSum_diag_def] at hW0
      have hfac : 2 * (n : ℝ) / (m : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hW0).resolve_left hfac
    have hsub : { W0 | f W0 = 0 } ⊆ { W0 | (∑ i : Fin n, ((badSet x W0 0 i).card : ℝ)) ≤ 0 } :=
      fun W0 hW0 => (hf_sub W0).trans_eq hW0
    have hp1 : (wInitLaw m d).real { W0 | f W0 = 0 } = 1 := by
      have hcompl : (wInitLaw m d).real { W0 | f W0 = 0 }ᶜ = 0 := by
        have h0 : (wInitLaw m d) { W0 | f W0 = 0 }ᶜ = 0 := ae_iff.mp hf0
        simp [Measure.real, h0]
      have hm_set : MeasurableSet { W0 : Fin m → Fin d → ℝ | f W0 = 0 } :=
        measurableSet_eq_fun (meas_sum Finset.univ fun i _ => meas_sum Finset.univ fun r _ =>
          Measurable.ite (measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs
            measurable_const) measurable_const measurable_const) measurable_const
      have hcm := measureReal_compl (μ := wInitLaw m d) hm_set
      rw [probReal_univ, hcompl] at hcm
      linarith
    have : (wInitLaw m d).real { W0 | (∑ i : Fin n, ((badSet x W0 0 i).card : ℝ)) ≤ 0 } ≥ 1 := by
      rw [← hp1]; exact measureReal_mono hsub
    simp only [mul_zero, zero_div]; linarith
  · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have ⟨hint_s, hexp_s⟩ := flipSum_integrable_and_exp hm x hx hR
    have hfac_pos : 0 < 2 * (n : ℝ) / (m : ℝ) := by positivity
    have hf_eq : ∀ W0, f W0 = ((m : ℝ) / (2 * (n : ℝ))) * flipSum x W0 R := fun W0 => by
      rw [flipSum_diag_def]; field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn), Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)]; rfl
    have hint_f : Integrable f (wInitLaw m d) := by
      have hfn : f = fun W0 => ((m : ℝ) / (2 * (n : ℝ))) * flipSum x W0 R := funext hf_eq
      rw [hfn]; exact hint_s.const_mul _
    have hexp_f : ∫ W0, f W0 ∂(wInitLaw m d) ≤ 2 * (m : ℝ) * (n : ℝ) * R / Real.sqrt (2 * Real.pi) := by
      simp_rw [hf_eq]; rw [integral_const_mul]
      calc ((m : ℝ) / (2 * (n : ℝ))) * _
          ≤ ((m : ℝ) / (2 * (n : ℝ))) * (4 * (n : ℝ) ^ 2 * R / Real.sqrt (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hexp_s (by positivity)
        _ = 2 * (m : ℝ) * (n : ℝ) * R / Real.sqrt (2 * Real.pi) := by field_simp; ring
    have hpi_gt : 2 < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
    have hexp_le : ∫ W0, f W0 ∂(wInitLaw m d) ≤ (m : ℝ) * (n : ℝ) * R := by
      refine hexp_f.trans ?_
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      nlinarith [show 0 ≤ (m : ℝ) * (n : ℝ) * R by positivity]
    have hm_lt := markov_prob_lt hint_f (ae_of_all _ fun W0 =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num)
      (by positivity : 0 < 1 * (m : ℝ) * (n : ℝ) * R / δ) (δ := δ) (by
        have hcalc : (m : ℝ) * (n : ℝ) * R / (1 * (m : ℝ) * (n : ℝ) * R / δ) = δ := by field_simp
        exact (div_le_div_of_nonneg_right hexp_le (by positivity)).trans_eq hcalc)
    exact hm_lt.trans (measureReal_mono fun W0 hW0 => (hf_sub W0).trans (le_of_lt hW0))

-- Claim 8 (Theorem 4.1, MAIN): linear convergence of discrete gradient descent
theorem prove_claim_8 : claim_8 := by
  intro C hC
  let c : ℝ := max 256 (5000000 * (C ^ 2 + 1) / (2 * Real.pi))
  let cη : ℝ := 1 / 16
  refine ⟨c, cη, by positivity, by norm_num, ?_⟩
  intro n d m x y δ η hn hd hm hδ0 hδ1 hη0 hη_le hx hy hlam hm_ge
  let lam0 := minEig (gramInf x)
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hηlam_le : η * lam0 / 2 ≤ 1 := by
    have h1 : η ≤ (1 / 16 : ℝ) * (lam0 / (n : ℝ) ^ 2) := by
      simpa only [cη, mul_div_assoc] using hη_le
    have h2 : lam0 / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hη_bd : η ≤ 1 / 32 := by linarith
    nlinarith
  let R : ℝ := Real.sqrt (2 * Real.pi) * lam0 * δ / (256 * (n : ℝ) ^ 2)
  have hR_pos : 0 < R := by positivity
  -- Event 1: minEig(H(0)) >= 3/4 * lam0 (fail prob <= δ/4)
  have hm_lem31 : (m : ℝ) ≥ 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) := by
    have hlog_le : Real.log ((n : ℝ) / (δ / 4)) ≤ 4 * (n : ℝ) / δ := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / (δ / 4) by positivity)
      have h2 : (n : ℝ) / (δ / 4) = 4 * (n : ℝ) / δ := by ring
      linarith
    have h2 : 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) ≤
        96 * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) := by
      have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 24 * ((n : ℝ) ^ 2 / lam0 ^ 2))
      have h3 : (n : ℝ) ^ 2 / lam0 ^ 2 * (4 * (n : ℝ) / δ) ≤
          4 * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) := by
        have hlam2 : lam0 ^ 2 ≤ 1 := by nlinarith
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
        have hn3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := pow_le_pow_of_ge_one hn1 (by omega)
        rw [show (n : ℝ) ^ 2 / lam0 ^ 2 * (4 * (n : ℝ) / δ) = 4 * ((n : ℝ) ^ 3 / (lam0 ^ 2 * δ)) by ring]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hden : lam0 ^ 4 * δ ^ 3 ≤ lam0 ^ 2 * δ :=
          mul_le_mul (by have : lam0 ^ 2 * lam0 ^ 2 ≤ lam0 ^ 2 * 1 := mul_le_mul_of_nonneg_left hlam2 (sq_nonneg lam0); linarith)
            (by have : δ * δ ^ 2 ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ2 (le_of_lt hδ0); linarith)
            (by positivity) (by positivity)
        exact div_le_div₀ (by positivity) hn3 (by positivity) hden
      linarith
    have hc_ge : 256 ≤ c := le_max_left _ _
    have hpos_rhs : 0 < (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) := by positivity
    calc 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4))
        ≤ 96 * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) := h2
      _ ≤ c * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) := by
          rw [mul_div_assoc]; nlinarith
      _ ≤ (m : ℝ) := hm_ge
  -- Event 2: flipSum x p.1 R < lam0 / 8 (fail prob <= δ/4)
  -- Notice flipSum < lam0/8 simultaneously gives:
  --   (a) ∀ W' within R, ||H(W') - H(0)||_2 < lam0/8 => lam_min(H(W')) > 5/8*lam0 > lam0/2
  --   (b) (n/m) * ∑_i |S_i^perp| <= (1/2) * flipSum < lam0/16!
  let B : ℝ := 4 * (n : ℝ) * (C ^ 2 + 1) / δ
  let G1 : Set (Fin m → Fin d → ℝ) :=
    ⋃ i : Fin n, ⋃ j : Fin n, { W0 | lam0 / (4 * (n : ℝ)) ≤ |gramMat x W0 i j - gramInf x i j| }
  have hG1_prob : (wInitLaw m d).real G1 ≤ δ / 4 := by
    have hbad : (wInitLaw m d).real G1 ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2) := by
      calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, (wInitLaw m d).real
              { W0 | lam0 / (4 * (n : ℝ)) ≤ |gramMat x W0 i j - gramInf x i j| } :=
            (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => measureReal_iUnion_fintype_le _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * Real.exp (-2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              gramMat_entry_conc hm x hx i j (by positivity)
        _ = _ := by simp; ring
    refine hbad.trans ?_
    have hlog_le : Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)) ≤ 3 * Real.log ((n : ℝ) / (δ / 4)) := by
      have hcmp : 2 * (n : ℝ) ^ 2 / (δ / 4) ≤ ((n : ℝ) / (δ / 4)) ^ 3 := by
        have hinv : (2 : ℝ) ≤ 1 / (δ / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
        have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
        have h2 : (1 / (δ / 4)) ^ 2 ≤ (1 / (δ / 4)) ^ 3 := by nlinarith [sq_nonneg (1 / (δ / 4))]
        calc 2 * (n : ℝ) ^ 2 / (δ / 4) = 2 * (n : ℝ) ^ 2 * (1 / (δ / 4)) := by ring
          _ ≤ (1 / (δ / 4)) * (n : ℝ) ^ 2 * (1 / (δ / 4)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (sq_nonneg (n : ℝ))) (by positivity)
          _ = (n : ℝ) ^ 2 * (1 / (δ / 4)) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 3 * (1 / (δ / 4)) ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((n : ℝ) / (δ / 4)) ^ 3 := by ring
      calc _ ≤ Real.log (((n : ℝ) / (δ / 4)) ^ 3) := Real.log_le_log (by positivity) hcmp
        _ = 3 * Real.log ((n : ℝ) / (δ / 4)) := by rw [Real.log_pow]; norm_num
    have hexp_ge : Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)) ≤ 2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 := by
      have hcalc : 2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 = (m : ℝ) * (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by
        field_simp; ring
      rw [hcalc]
      refine hlog_le.trans ?_
      have := mul_le_mul_of_nonneg_right hm_lem31 (by positivity : 0 ≤ lam0 ^ 2 / (8 * (n : ℝ) ^ 2))
      calc 3 * Real.log ((n : ℝ) / (δ / 4))
          = 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) *
              (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam; field_simp [hlam_ne, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]; ring
        _ ≤ _ := this
    have he : Real.exp (-2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2) ≤ (δ / 4) / (2 * (n : ℝ) ^ 2) := by
      have := Real.exp_le_exp.mpr (by linarith : -2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 ≤
        -Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)))
      rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at this
    calc 2 * (n : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2)
        ≤ 2 * (n : ℝ) ^ 2 * ((δ / 4) / (2 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = δ / 4 := by field_simp
  let G2 : Set (Fin m → Fin d → ℝ) := { W0 | lam0 / 8 ≤ flipSum x W0 R }
  have hG2_prob : (wInitLaw m d).real G2 ≤ δ / 4 := by
    have ⟨hint, hexp⟩ := flipSum_integrable_and_exp hm x hx (le_of_lt hR_pos)
    have hcalc : 4 * (n : ℝ) ^ 2 * R / Real.sqrt (2 * Real.pi) / (lam0 / 8) = δ / 8 := by
      simp only [R]
      have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam
      field_simp [hlam_ne, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn), (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
      ring
    have := markov_real hint (ae_of_all _ fun W0 => flipSum_nonneg x W0 R) (by positivity : 0 < lam0 / 8)
    have hle := div_le_div_of_nonneg_right hexp (by positivity : 0 ≤ lam0 / 8)
    linarith
  let G3 : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    { p | B ≤ vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) }
  have hG3_prob : (initLaw m d).real G3 ≤ δ / 4 := by
    have ⟨hexp, hint⟩ := initLaw_expected_sq_err_le hm x y C hC hx hy
    have hcalc : ((n : ℝ) * (C ^ 2 + 1)) / B = δ / 4 := by
      simp only [B]; field_simp [ne_of_gt hδ0, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    exact (markov_real hint (ae_of_all _ fun _ => vecNormSq_nonneg _) (by positivity : 0 < B)).trans
      ((div_le_div_of_nonneg_right hexp (by positivity : 0 ≤ B)).trans_eq hcalc)
  let G4 : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    { p | ¬ (∀ r : Fin m, p.2 r = 1 ∨ p.2 r = -1) }
  have hG4_prob : (initLaw m d).real G4 = 0 := by
    have hae : ∀ᵐ p ∂(initLaw m d), ∀ r : Fin m, p.2 r = 1 ∨ p.2 r = -1 :=
      (measurePreserving_snd (μ := wInitLaw m d) (ν := aInitLaw m)).quasiMeasurePreserving.ae (aInitLaw_ae m)
    have h0 : (initLaw m d) G4 = 0 := ae_iff.mp hae
    simp [Measure.real, h0]
  let BadAll : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    (Prod.fst ⁻¹' G1) ∪ (Prod.fst ⁻¹' G2) ∪ G3 ∪ G4
  have hBadAll_meas : MeasurableSet BadAll := by
    have hm1 : MeasurableSet G1 := measurable_gramMat_bad x (lam0 / (4 * (n : ℝ)))
    have hm2 : MeasurableSet G2 := measurableSet_le measurable_const (by
      have : (fun W0 => flipSum x W0 R) = fun W0 => (2 * (n : ℝ) / (m : ℝ)) *
          ∑ i : Fin n, ∑ r : Fin m, if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0 :=
        funext fun W0 => flipSum_diag_def x W0 R
      rw [this]
      exact measurable_const.mul (meas_sum Finset.univ fun i _ => meas_sum Finset.univ fun r _ =>
        Measurable.ite (measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs
          measurable_const) measurable_const measurable_const))
    have hm3 : MeasurableSet G3 := measurableSet_le measurable_const (measurable_initErrSq x y)
    have hm4 : MeasurableSet G4 := by
      have heq : G4 = (⋂ r : Fin m, ({ p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) | p.2 r = 1 } ∪
          { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) | p.2 r = -1 }))ᶜ := by
        ext p; simp only [G4, Set.mem_compl_iff, Set.mem_iInter, Set.mem_union, Set.mem_setOf_eq]
      rw [heq]
      exact (MeasurableSet.iInter fun r : Fin m =>
        (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_snd) measurable_const).union
        (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_snd) measurable_const)).compl
    exact (((measurable_fst hm1).union (measurable_fst hm2)).union hm3).union hm4
  have hBadAll_prob : (initLaw m d).real BadAll ≤ δ := by
    have hmp : MeasurePreserving Prod.fst (initLaw m d) (wInitLaw m d) := measurePreserving_fst
    have h1 : (initLaw m d).real (Prod.fst ⁻¹' G1) ≤ δ / 4 := by
      have hm1 : MeasurableSet G1 := measurable_gramMat_bad x (lam0 / (4 * (n : ℝ)))
      rw [Measure.real, hmp.measure_preimage hm1.nullMeasurableSet]; exact hG1_prob
    have h2 : (initLaw m d).real (Prod.fst ⁻¹' G2) ≤ δ / 4 := by
      have hm2 : MeasurableSet G2 := measurableSet_le measurable_const (by
        have : (fun W0 => flipSum x W0 R) = fun W0 => (2 * (n : ℝ) / (m : ℝ)) *
            ∑ i : Fin n, ∑ r : Fin m, if |vecDot (W0 r) (x i)| ≤ R then (1 : ℝ) else 0 :=
          funext fun W0 => flipSum_diag_def x W0 R
        rw [this]
        exact measurable_const.mul (meas_sum Finset.univ fun i _ => meas_sum Finset.univ fun r _ =>
          Measurable.ite (measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs
            measurable_const) measurable_const measurable_const))
      rw [Measure.real, hmp.measure_preimage hm2.nullMeasurableSet]; exact hG2_prob
    have hunion := measureReal_union4_le (μ := initLaw m d) (Prod.fst ⁻¹' G1) (Prod.fst ⁻¹' G2) G3 G4
    linarith
  have hGood_prob : (initLaw m d).real BadAllᶜ ≥ 1 - δ := by
    rw [measureReal_compl hBadAll_meas, probReal_univ]; linarith
  refine hGood_prob.trans (measureReal_mono ?_)
  rintro ⟨W0, a0⟩ hp
  simp only [Set.mem_compl_iff, BadAll, Set.mem_union, Set.mem_preimage, not_or] at hp
  obtain ⟨⟨⟨hG1, hG2⟩, hG3⟩, hG4⟩ := hp
  have ha0 : ∀ r : Fin m, a0 r = 1 ∨ a0 r = -1 := by by_contra h; exact hG4 h
  have hflip : flipSum x W0 R < lam0 / 8 := lt_of_not_ge hG2
  have hu0_lt : vecNormSq (fun i => y i - nnPred W0 a0 (x i)) < B := by
    have heq : vecNormSq (fun i => y i - nnPred W0 a0 (x i)) =
        vecNormSq (fun i => nnPred W0 a0 (x i) - y i) := by
      unfold vecNormSq; apply Finset.sum_congr rfl; intro i _; ring
    rw [heq]; exact lt_of_not_ge hG3
  have hH0 : minEig (gramMat x W0) ≥ 3 * lam0 / 4 := by
    have hfrob : matOpNorm (gramMat x W0 - gramInf x) ≤ lam0 / 4 := by
      refine (matOpNorm_le_frob hn _).trans ?_
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc ∑ i : Fin n, ∑ j : Fin n, ((gramMat x W0 - gramInf x) i j) ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (lam0 / (4 * (n : ℝ))) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro j _
            have hlt : |gramMat x W0 i j - gramInf x i j| < lam0 / (4 * (n : ℝ)) := by
              by_contra hge; push_neg at hge
              exact hG1 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hge⟩⟩)
            change (gramMat x W0 i j - gramInf x i j) ^ 2 ≤ (lam0 / (4 * (n : ℝ))) ^ 2
            rw [← sq_abs (gramMat x W0 i j - gramInf x i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hlt) 2
        _ = (lam0 / 4) ^ 2 := by simp; field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    have := minEig_sub_ge hn (gramInf x) (gramMat x W0)
    linarith
  let R' : ℝ := 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) /
    (Real.sqrt (m : ℝ) * lam0)
  have hR'_lt : R' < R := by
    have hsq : R' ^ 2 < R ^ 2 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hR'_sq : R' ^ 2 = 16 * (n : ℝ) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) /
          ((m : ℝ) * lam0 ^ 2) := by
        simp only [R', div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
          Real.sq_sqrt (Nat.cast_nonneg m), vecNorm_sq]; ring
      rw [hR'_sq]
      have h1 : 16 * (n : ℝ) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) / ((m : ℝ) * lam0 ^ 2) <
          16 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hu0_lt (by positivity)) (by positivity)
      have h2 : 16 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) ≤ R ^ 2 := by
        have hR_sq : R ^ 2 = 2 * Real.pi * lam0 ^ 2 * δ ^ 2 / (256 ^ 2 * (n : ℝ) ^ 4) := by
          simp only [R, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]; ring
        rw [hR_sq, show 16 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) =
            64 * (n : ℝ) ^ 2 * (C ^ 2 + 1) / ((m : ℝ) * lam0 ^ 2 * δ) by simp only [B]; field_simp; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hc_ge : 5000000 * (C ^ 2 + 1) / (2 * Real.pi) ≤ c := le_max_right _ _
        have hm_low : (5000000 * (C ^ 2 + 1) / (2 * Real.pi)) * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) ≤ (m : ℝ) := by
          have := mul_le_mul_of_nonneg_right hc_ge (by positivity : 0 ≤ (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3))
          linarith [show c * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) = c * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) by ring,
            show (5000000 * (C ^ 2 + 1) / (2 * Real.pi)) * ((n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3)) =
              (5000000 * (C ^ 2 + 1) / (2 * Real.pi)) * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) by ring]
        have hmul := mul_le_mul_of_nonneg_right hm_low
          (by positivity : 0 ≤ 2 * Real.pi * lam0 ^ 4 * δ ^ 3)
        have hsimp : (5000000 * (C ^ 2 + 1) / (2 * Real.pi)) * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) *
            (2 * Real.pi * lam0 ^ 4 * δ ^ 3) = 5000000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by
          have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam; field_simp [hlam_ne, ne_of_gt hδ0, ne_of_gt Real.pi_pos]
        rw [hsimp] at hmul
        have h45 : 4194304 * (C ^ 2 + 1) * (n : ℝ) ^ 6 ≤ 5000000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by
          have : 0 ≤ (C ^ 2 + 1) * (n : ℝ) ^ 6 := by positivity
          linarith
        calc 64 * (n : ℝ) ^ 2 * (C ^ 2 + 1) * (256 ^ 2 * (n : ℝ) ^ 4)
            = 4194304 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by ring
          _ ≤ 5000000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := h45
          _ ≤ (m : ℝ) * (2 * Real.pi * lam0 ^ 4 * δ ^ 3) := hmul
          _ = 2 * Real.pi * lam0 ^ 2 * δ ^ 2 * ((m : ℝ) * lam0 ^ 2 * δ) := by ring
      linarith
    have hR'_nn : 0 ≤ R' :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hlam))
    nlinarith [sq_nonneg (R - R')]
  -- Strong induction on k
  let u := fun k i => nnPred (gdIter x y a0 η W0 k) a0 (x i)
  have hmain : ∀ k : ℕ, vecNormSq (fun i => y i - u k i) ≤
      (1 - η * lam0 / 2) ^ k * vecNormSq (fun i => y i - u 0 i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp
      | succ k =>
        let Wk := gdIter x y a0 η W0 k
        let Wk1 := gdIter x y a0 η W0 (k + 1)
        have hWk_close : ∀ r : Fin m, vecNorm (fun j => W0 r j - Wk r j) ≤ R := by
          cases k with
          | zero => intro r; simp [Wk, gdIter, vecNorm, vecNormSq, le_of_lt hR_pos]
          | succ k' =>
            intro r
            have hsym : vecNorm (fun j => W0 r j - Wk r j) = vecNorm (fun j => Wk r j - W0 r j) := by
              unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro j _; ring
            rw [hsym]
            exact (prove_claim_9 n d m k' x y a0 W0 η hn hd hm hη0 hx
              (fun r => (ha0 r).symm) hlam hηlam_le (fun j hj => ih j (by omega)) r).trans (le_of_lt hR'_lt)
        have hWk1_close : ∀ r : Fin m, vecNorm (fun j => W0 r j - Wk1 r j) ≤ R := fun r => by
          have hsym : vecNorm (fun j => W0 r j - Wk1 r j) = vecNorm (fun j => Wk1 r j - W0 r j) := by
            unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro j _; ring
          rw [hsym]
          exact (prove_claim_9 n d m k x y a0 W0 η hn hd hm hη0 hx
            (fun r => (ha0 r).symm) hlam hηlam_le (fun j hj => ih j (by omega)) r).trans (le_of_lt hR'_lt)
        -- Decompose u_i(k+1) - u_i(k) = I1_i + I2_i using bad set B_i = {r | |W0_r · x_i| <= R}
        let Bi : Fin n → Finset (Fin m) := fun i =>
          Finset.univ.filter (fun r => |vecDot (W0 r) (x i)| ≤ R)
        have hBi_sum : (2 * (n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ) < lam0 / 8 := by
          have heq : (2 * (n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ) = flipSum x W0 R := by
            rw [flipSum_diag_def]; congr 1; apply Finset.sum_congr rfl; intro i _
            rw [Finset.card_filter, Nat.cast_sum]
            apply Finset.sum_congr rfl; intro r _
            by_cases h : |vecDot (W0 r) (x i)| ≤ R <;> simp [h]
          rwa [heq]
        have hdu_decomp : ∀ i : Fin n, u (k + 1) i - u k i =
            η * ∑ j : Fin n, (y j - u k j) * (gramMat x Wk i j -
              (m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r ∈ Bi i, reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))) +
            (Real.sqrt (m : ℝ))⁻¹ * ∑ r ∈ Bi i, a0 r *
              (relu (vecDot (Wk1 r) (x i)) - relu (vecDot (Wk r) (x i))) := by
          intro i
          have hno_flip : ∀ r : Fin m, r ∉ Bi i →
              relu (vecDot (Wk1 r) (x i)) - relu (vecDot (Wk r) (x i)) =
                reluInd (vecDot (Wk r) (x i)) * (vecDot (Wk1 r) (x i) - vecDot (Wk r) (x i)) := by
            intro r hr
            simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
            have hd1 : |vecDot (W0 r) (x i) - vecDot (Wk r) (x i)| ≤ R := by
              rw [← vecDot_sub_left]
              calc _ ≤ vecNorm (fun l => W0 r l - Wk r l) * vecNorm (x i) := abs_vecDot_le _ _
                _ = vecNorm (fun l => W0 r l - Wk r l) := by rw [vecNorm_eq_one_of_sq (hx i), mul_one]
                _ ≤ R := hWk_close r
            have hd2 : |vecDot (W0 r) (x i) - vecDot (Wk1 r) (x i)| ≤ R := by
              rw [← vecDot_sub_left]
              calc _ ≤ vecNorm (fun l => W0 r l - Wk1 r l) * vecNorm (x i) := abs_vecDot_le _ _
                _ = vecNorm (fun l => W0 r l - Wk1 r l) := by rw [vecNorm_eq_one_of_sq (hx i), mul_one]
                _ ≤ R := hWk1_close r
            rcases lt_abs.mp hr with hp | hn
            · have hp1 : 0 ≤ vecDot (Wk r) (x i) := by linarith [(abs_le.mp hd1).2]
              have hp2 : 0 ≤ vecDot (Wk1 r) (x i) := by linarith [(abs_le.mp hd2).2]
              simp [relu, reluInd, max_eq_left hp1, max_eq_left hp2, hp1]
            · have hn1 : vecDot (Wk r) (x i) < 0 := by linarith [(abs_le.mp hd1).1]
              have hn2 : vecDot (Wk1 r) (x i) < 0 := by linarith [(abs_le.mp hd2).1]
              simp [relu, reluInd, max_eq_right (le_of_lt hn1), max_eq_right (le_of_lt hn2), not_le_of_gt hn1]
          have hlin : (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a0 r *
              (reluInd (vecDot (Wk r) (x i)) * (vecDot (Wk1 r) (x i) - vecDot (Wk r) (x i))) =
              η * ∑ j : Fin n, (y j - u k j) * gramMat x Wk i j := by
            have hsq_m : (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
            have ha1 : ∀ r : Fin m, (a0 r) ^ 2 = 1 := fun r => by rcases ha0 r with h | h <;> ((try dsimp only at h); rw [h]; norm_num)
            have hdot : ∀ r : Fin m, vecDot (Wk1 r) (x i) - vecDot (Wk r) (x i) =
                η * (Real.sqrt (m : ℝ))⁻¹ * ∑ j : Fin n, (y j - u k j) * a0 r *
                  reluInd (vecDot (Wk r) (x j)) * vecDot (x i) (x j) := fun r => by
              rw [← vecDot_sub_left]
              have hstep_r : (fun l => Wk1 r l - Wk r l) = fun l => -η * gradW x y a0 Wk r l := by
                funext l; simp [Wk1, Wk, gdIter, gdStep]
              rw [hstep_r]
              change ∑ l : Fin d, (-η * gradW x y a0 Wk r l) * x i l = _
              unfold gradW
              simp_rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              change _ = η * (Real.sqrt (m : ℝ))⁻¹ * ((y j - u k j) * a0 r *
                reluInd (vecDot (Wk r) (x j)) * ∑ l : Fin d, x i l * x j l)
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro l _; dsimp only [u, Wk]; ring
            simp_rw [hdot]
            calc (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a0 r * (reluInd (vecDot (Wk r) (x i)) *
                    (η * (Real.sqrt (m : ℝ))⁻¹ * ∑ j : Fin n, (y j - u k j) * a0 r *
                      reluInd (vecDot (Wk r) (x j)) * vecDot (x i) (x j)))
                = η * ((Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹) *
                    ∑ r : Fin m, ∑ j : Fin n, (y j - u k j) * vecDot (x i) (x j) *
                      ((a0 r) ^ 2 * reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))) := by
                  simp only [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro r _
                  apply Finset.sum_congr rfl; intro j _; ring
              _ = η * ∑ j : Fin n, (y j - u k j) * gramMat x Wk i j := by
                  rw [hsq_m, mul_assoc, Finset.sum_comm, Finset.mul_sum]
                  congr 1; apply Finset.sum_congr rfl; intro j _
                  simp_rw [ha1, one_mul]
                  unfold gramMat
                  simp only [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro r _
                  unfold reluInd
                  by_cases h1 : 0 ≤ vecDot (Wk r) (x i) <;> by_cases h2 : 0 ≤ vecDot (Wk r) (x j) <;> simp [h1, h2] <;> ring
          have hsub_part : (Real.sqrt (m : ℝ))⁻¹ * ∑ r ∈ Bi i, a0 r *
              (reluInd (vecDot (Wk r) (x i)) * (vecDot (Wk1 r) (x i) - vecDot (Wk r) (x i))) =
              η * ∑ j : Fin n, (y j - u k j) * ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r ∈ Bi i, reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))) := by
            have hsq_m : (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
            have ha1 : ∀ r : Fin m, (a0 r) ^ 2 = 1 := fun r => by rcases ha0 r with h | h <;> ((try dsimp only at h); rw [h]; norm_num)
            have hdot : ∀ r : Fin m, vecDot (Wk1 r) (x i) - vecDot (Wk r) (x i) =
                η * (Real.sqrt (m : ℝ))⁻¹ * ∑ j : Fin n, (y j - u k j) * a0 r *
                  reluInd (vecDot (Wk r) (x j)) * vecDot (x i) (x j) := fun r => by
              rw [← vecDot_sub_left]
              have hstep_r : (fun l => Wk1 r l - Wk r l) = fun l => -η * gradW x y a0 Wk r l := by
                funext l; simp [Wk1, Wk, gdIter, gdStep]
              rw [hstep_r]
              change ∑ l : Fin d, (-η * gradW x y a0 Wk r l) * x i l = _
              unfold gradW
              simp_rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              change _ = η * (Real.sqrt (m : ℝ))⁻¹ * ((y j - u k j) * a0 r *
                reluInd (vecDot (Wk r) (x j)) * ∑ l : Fin d, x i l * x j l)
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro l _; dsimp only [u, Wk]; ring
            simp_rw [hdot]
            calc _ = η * ((Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹) *
                    ∑ r ∈ Bi i, ∑ j : Fin n, (y j - u k j) * vecDot (x i) (x j) *
                      ((a0 r) ^ 2 * reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))) := by
                  simp only [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro r _
                  apply Finset.sum_congr rfl; intro j _; ring
              _ = _ := by
                  rw [hsq_m, mul_assoc, Finset.sum_comm, Finset.mul_sum]
                  congr 1; apply Finset.sum_congr rfl; intro j _
                  simp_rw [ha1, one_mul]
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro r _; ring
          have hu_diff : u (k + 1) i - u k i = (Real.sqrt (m : ℝ))⁻¹ *
              ∑ r : Fin m, a0 r * (relu (vecDot (Wk1 r) (x i)) - relu (vecDot (Wk r) (x i))) := by
            unfold u nnPred; rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; apply Finset.sum_congr rfl; intro r _; ring
          rw [hu_diff]
          have hsplit : ∀ f g : Fin m → ℝ, (∀ r, r ∉ Bi i → f r = g r) →
              ∑ r : Fin m, f r = ∑ r : Fin m, g r + ∑ r ∈ Bi i, f r - ∑ r ∈ Bi i, g r := by
            intro f g hfg
            have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Bi i) f).symm
            have h2 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Bi i) g).symm
            have heq : ∑ r ∈ Finset.univ.filter (· ∉ Bi i), f r =
                ∑ r ∈ Finset.univ.filter (· ∉ Bi i), g r :=
              Finset.sum_congr rfl fun r hr => hfg r (Finset.mem_filter.mp hr).2
            have hfBi : Finset.univ.filter (· ∈ Bi i) = Bi i := by ext r; simp
            rw [hfBi] at h1 h2; linarith
          rw [hsplit _ _ (fun r hr => by rw [hno_flip r hr]), mul_sub, mul_add, hlin, hsub_part]
          have hsimp : ∑ j : Fin n, (y j - u k j) * (gramMat x Wk i j -
              (m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r ∈ Bi i, reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))) =
              ∑ j : Fin n, (y j - u k j) * gramMat x Wk i j -
              ∑ j : Fin n, (y j - u k j) * ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r ∈ Bi i, reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
          rw [hsimp]; ring
        -- Bound quadratic term ||u(k+1) - u(k)||^2 <= η^2 * n^2 * ||y - u(k)||^2
        have hstep_sq : vecNormSq (fun i => u (k + 1) i - u k i) ≤
            η ^ 2 * (n : ℝ) ^ 2 * vecNormSq (fun i => y i - u k i) := by
          unfold vecNormSq
          calc ∑ i : Fin n, (u (k + 1) i - u k i) ^ 2
              ≤ ∑ _i : Fin n, (η ^ 2 * (n : ℝ) * vecNormSq (fun j => y j - u k j)) := by
                apply Finset.sum_le_sum; intro i _
                have hi : |u (k + 1) i - u k i| ≤
                    η * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) := by
                  have hd : u (k + 1) i - u k i = (Real.sqrt (m : ℝ))⁻¹ *
                      ∑ r : Fin m, a0 r * (relu (vecDot (Wk1 r) (x i)) - relu (vecDot (Wk r) (x i))) := by
                    unfold u nnPred; rw [← mul_sub, ← Finset.sum_sub_distrib]
                    congr 1; apply Finset.sum_congr rfl; intro r _; ring
                  rw [hd, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
                  calc _ ≤ (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
                          η * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / Real.sqrt (m : ℝ) := by
                        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                        rw [abs_mul]; have ha1 : |a0 r| = 1 := by rcases ha0 r with h | h <;> simp [h]
                        rw [ha1, one_mul]
                        refine (relu_sub_abs_le _ _).trans ?_
                        rw [← vecDot_sub_left]
                        have hsr : (fun l => Wk1 r l - Wk r l) = fun l => -η * gradW x y a0 Wk r l := by
                          funext l; simp [Wk1, Wk, gdIter, gdStep]
                        calc |vecDot (fun l => Wk1 r l - Wk r l) (x i)|
                            ≤ vecNorm (fun l => Wk1 r l - Wk r l) * vecNorm (x i) := abs_vecDot_le _ _
                          _ = η * vecNorm (gradW x y a0 Wk r) := by
                              rw [hsr, vecNorm_smul, abs_neg, abs_of_pos hη0, vecNorm_eq_one_of_sq (hx i), mul_one]
                          _ ≤ η * (Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / Real.sqrt (m : ℝ)) := by
                              have hg := gradW_vecNorm_le hm x y a0 Wk r hx
                              rw [ha1, one_mul] at hg
                              exact mul_le_mul_of_nonneg_left hg (le_of_lt hη0)
                          _ = _ := by ring
                    _ = η * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) := by
                        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                        have hm_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
                        field_simp [hm_ne]
                        rw [Real.sq_sqrt (Nat.cast_nonneg m)]
                calc (u (k + 1) i - u k i) ^ 2
                    = |u (k + 1) i - u k i| ^ 2 := (sq_abs _).symm
                  _ ≤ (η * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j)) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) hi 2
                  _ = η ^ 2 * (n : ℝ) * vecNormSq (fun j => y j - u k j) := by
                      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), vecNorm_sq]
            _ = η ^ 2 * (n : ℝ) ^ 2 * vecNormSq (fun j => y j - u k j) := by simp; ring
        -- Bound perturbation terms H^perp and I2
        let Hperp : Matrix (Fin n) (Fin n) ℝ := fun i j =>
          (m : ℝ)⁻¹ * vecDot (x i) (x j) *
            ∑ r ∈ Bi i, reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))
        have hHperp_op : matOpNorm Hperp ≤ lam0 / 16 := by
          refine (matOpNorm_le_sum_abs hn _).trans ?_
          have hle : ∑ i : Fin n, ∑ j : Fin n, |Hperp i j| ≤
              ((n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ) := by
            calc ∑ i : Fin n, ∑ j : Fin n, |Hperp i j|
                ≤ ∑ i : Fin n, ∑ _j : Fin n, ((m : ℝ)⁻¹ * ((Bi i).card : ℝ)) := by
                  apply Finset.sum_le_sum; intro i _
                  apply Finset.sum_le_sum; intro j _
                  unfold Hperp
                  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
                  have hdot : |vecDot (x i) (x j)| ≤ 1 := by
                    have h := abs_vecDot_le (x i) (x j)
                    rw [vecNorm, hx i, Real.sqrt_one, vecNorm, hx j, Real.sqrt_one, mul_one] at h; exact h
                  have hsum_le : |∑ r ∈ Bi i, reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))| ≤
                      ((Bi i).card : ℝ) := by
                    calc _ ≤ ∑ r ∈ Bi i, |reluInd (vecDot (Wk r) (x i)) * reluInd (vecDot (Wk r) (x j))| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _r ∈ Bi i, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
                          have h1 := reluInd_bounds (vecDot (Wk r) (x i))
                          have h2 := reluInd_bounds (vecDot (Wk r) (x j))
                          rw [abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]; nlinarith
                      _ = ((Bi i).card : ℝ) := by simp
                  calc (m : ℝ)⁻¹ * |vecDot (x i) (x j)| * _
                      ≤ (m : ℝ)⁻¹ * 1 * ((Bi i).card : ℝ) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hdot (inv_nonneg.mpr (Nat.cast_nonneg m)))
                          hsum_le (abs_nonneg _) (by positivity)
                    _ = (m : ℝ)⁻¹ * ((Bi i).card : ℝ) := by ring
              _ = ((n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← Finset.mul_sum]; ring
          have h2 : (2 * (n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ) = 2 * (((n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ)) := by ring
          linarith
        let errVec : Fin n → ℝ := fun i =>
          (Real.sqrt (m : ℝ))⁻¹ * ∑ r ∈ Bi i, a0 r *
            (relu (vecDot (Wk1 r) (x i)) - relu (vecDot (Wk r) (x i)))
        have herr_bd : ∑ i : Fin n, |errVec i| ≤
            η * (lam0 / 8) * vecNorm (fun j => y j - u k j) := by
          have hterm : ∀ i : Fin n, |errVec i| ≤
              2 * η * ((Bi i).card : ℝ) * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / (m : ℝ) := by
            intro i
            unfold errVec
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
            calc _ ≤ (Real.sqrt (m : ℝ))⁻¹ * ∑ r ∈ Bi i,
                    2 * η * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / Real.sqrt (m : ℝ) := by
                  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                  rw [abs_mul]; have ha1 : |a0 r| = 1 := by rcases ha0 r with h | h <;> simp [h]
                  rw [ha1, one_mul]
                  have hlip : |relu (vecDot (Wk1 r) (x i)) - relu (vecDot (Wk r) (x i))| ≤
                      2 * |vecDot (Wk1 r) (x i) - vecDot (Wk r) (x i)| := by
                    have h1 := relu_sub_abs_le (vecDot (Wk1 r) (x i)) (vecDot (Wk r) (x i))
                    linarith [abs_nonneg (vecDot (Wk1 r) (x i) - vecDot (Wk r) (x i))]
                  have hd : |vecDot (Wk1 r) (x i) - vecDot (Wk r) (x i)| ≤
                      η * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / Real.sqrt (m : ℝ) := by
                    rw [← vecDot_sub_left]
                    have hsr : (fun l => Wk1 r l - Wk r l) = fun l => -η * gradW x y a0 Wk r l := by
                      funext l; simp [Wk1, Wk, gdIter, gdStep]
                    calc |vecDot (fun l => Wk1 r l - Wk r l) (x i)|
                        ≤ vecNorm (fun l => Wk1 r l - Wk r l) * vecNorm (x i) := abs_vecDot_le _ _
                      _ = η * vecNorm (gradW x y a0 Wk r) := by
                          rw [hsr, vecNorm_smul, abs_neg, abs_of_pos hη0, vecNorm_eq_one_of_sq (hx i), mul_one]
                      _ ≤ η * (Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / Real.sqrt (m : ℝ)) := by
                          have hg := gradW_vecNorm_le hm x y a0 Wk r hx
                          rw [ha1, one_mul] at hg
                          exact mul_le_mul_of_nonneg_left hg (le_of_lt hη0)
                      _ = _ := by ring
                  exact hlip.trans ((mul_le_mul_of_nonneg_left hd (by norm_num)).trans_eq (by ring))
              _ = 2 * η * ((Bi i).card : ℝ) * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / (m : ℝ) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
                  have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
                    Real.mul_self_sqrt (Nat.cast_nonneg m)
                  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
                  field_simp [ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)), hm_ne]
                  rw [Real.sq_sqrt (Nat.cast_nonneg m)]; ring
          calc ∑ i : Fin n, |errVec i|
              ≤ ∑ i : Fin n, 2 * η * ((Bi i).card : ℝ) * Real.sqrt (n : ℝ) *
                  vecNorm (fun j => y j - u k j) / (m : ℝ) := Finset.sum_le_sum fun i _ => hterm i
            _ = η * ((2 * Real.sqrt (n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ)) *
                  vecNorm (fun j => y j - u k j) := by
                calc ∑ i : Fin n, 2 * η * ((Bi i).card : ℝ) * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / (m : ℝ)
                    = (2 * η * Real.sqrt (n : ℝ) * vecNorm (fun j => y j - u k j) / (m : ℝ)) *
                        ∑ i : Fin n, ((Bi i).card : ℝ) := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                  _ = _ := by ring
            _ ≤ η * (lam0 / 8) * vecNorm (fun j => y j - u k j) := by
                apply mul_le_mul_of_nonneg_right _ (vecNorm_nonneg _)
                apply mul_le_mul_of_nonneg_left _ (le_of_lt hη0)
                have hsn : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
                  apply Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
                have : (2 * Real.sqrt (n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ) ≤
                    (2 * (n : ℝ) / (m : ℝ)) * ∑ i : Fin n, ((Bi i).card : ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)
                  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
                linarith
        -- Final one-step contraction
        let r_vec : Fin n → ℝ := fun i => y i - u k i
        have hmin_k : lam0 / 2 ≤ minEig (gramMat x Wk) := by
          have hop := (gramMat_sub_opNorm_le_flipSum hn hm x hx W0 Wk hWk_close).trans_lt hflip
          have := minEig_sub_ge hn (gramMat x W0) (gramMat x Wk)
          linarith
        have hquad_k : (lam0 / 2) * vecNormSq r_vec ≤ dotProduct r_vec ((gramMat x Wk).mulVec r_vec) :=
          (minEig_ge_iff hn (gramMat x Wk) (lam0 / 2)).mp hmin_k r_vec
        have hquad_p : -((lam0 / 16) * vecNormSq r_vec) ≤ dotProduct r_vec (Hperp.mulVec r_vec) := by
          have h := abs_quad_le_matOpNorm hn Hperp r_vec
          have := mul_le_mul_of_nonneg_right hHperp_op (vecNormSq_nonneg r_vec)
          linarith [(abs_le.mp h).1]
        have herr_inner : |∑ i : Fin n, r_vec i * errVec i| ≤
            (∑ i : Fin n, |errVec i|) * vecNorm r_vec := by
          calc |∑ i : Fin n, r_vec i * errVec i|
              ≤ ∑ i : Fin n, |r_vec i| * |errVec i| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
            _ ≤ ∑ i : Fin n, vecNorm r_vec * |errVec i| := Finset.sum_le_sum fun i _ => by
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                apply abs_le_of_sq_le_sq _ (vecNorm_nonneg _); rw [vecNorm_sq]
                exact Finset.single_le_sum (fun j _ => sq_nonneg (r_vec j)) (Finset.mem_univ i)
            _ = (∑ i : Fin n, |errVec i|) * vecNorm r_vec := by rw [← Finset.mul_sum, mul_comm]
        have hexp : vecNormSq (fun i => y i - u (k + 1) i) =
            vecNormSq r_vec - 2 * η * dotProduct r_vec ((gramMat x Wk).mulVec r_vec) +
            2 * η * dotProduct r_vec (Hperp.mulVec r_vec) -
            2 * ∑ i : Fin n, r_vec i * errVec i +
            vecNormSq (fun i => u (k + 1) i - u k i) := by
          unfold vecNormSq Matrix.mulVec dotProduct
          have hpt : ∀ i : Fin n, u (k + 1) i - u k i =
              η * ∑ j : Fin n, gramMat x Wk i j * r_vec j -
              η * ∑ j : Fin n, Hperp i j * r_vec j + errVec i := fun i => by
            rw [hdu_decomp i]
            have h1 : ∑ j : Fin n, (y j - u k j) * (gramMat x Wk i j - Hperp i j) =
                ∑ j : Fin n, gramMat x Wk i j * r_vec j - ∑ j : Fin n, Hperp i j * r_vec j := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; dsimp only [r_vec]; ring
            change η * ∑ j : Fin n, (y j - u k j) * (gramMat x Wk i j - Hperp i j) + errVec i = _
            rw [h1]; ring
          have hsq : ∀ i : Fin n, (y i - u (k + 1) i) ^ 2 =
              (r_vec i) ^ 2 - 2 * r_vec i * (u (k + 1) i - u k i) + (u (k + 1) i - u k i) ^ 2 :=
            fun i => by simp only [r_vec]; ring
          simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hmid : ∑ i : Fin n, 2 * r_vec i * (u (k + 1) i - u k i) =
              2 * η * ∑ i : Fin n, r_vec i * ∑ j : Fin n, gramMat x Wk i j * r_vec j -
              2 * η * ∑ i : Fin n, r_vec i * ∑ j : Fin n, Hperp i j * r_vec j +
              2 * ∑ i : Fin n, r_vec i * errVec i := by
            simp_rw [hpt]
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            have ha : ∀ f : Fin n → ℝ, ∑ i : Fin n, 2 * r_vec i * (η * f i) = 2 * η * ∑ i : Fin n, r_vec i * f i := fun f => by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
            have hb : ∑ i : Fin n, 2 * r_vec i * errVec i = 2 * ∑ i : Fin n, r_vec i * errVec i := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
            rw [ha, ha, hb]
          rw [hmid]; ring
        have hη_sq : η ^ 2 * (n : ℝ) ^ 2 ≤ η * lam0 / 16 := by
          have : η * (n : ℝ) ^ 2 ≤ lam0 / 16 := by
            have := mul_le_mul_of_nonneg_right hη_le (by positivity : 0 ≤ (n : ℝ) ^ 2)
            calc η * (n : ℝ) ^ 2 ≤ cη * lam0 / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := this
              _ = lam0 / 16 := by simp only [cη]; field_simp
          nlinarith
        have hstep_contr : vecNormSq (fun i => y i - u (k + 1) i) ≤
            (1 - η * lam0 / 2) * vecNormSq r_vec := by
          have h1 : 2 * η * dotProduct r_vec ((gramMat x Wk).mulVec r_vec) ≥
              η * lam0 * vecNormSq r_vec := by nlinarith
          have h2 : 2 * η * dotProduct r_vec (Hperp.mulVec r_vec) ≤
              η * lam0 / 8 * vecNormSq r_vec := by
            have h := abs_quad_le_matOpNorm hn Hperp r_vec
            calc 2 * η * dotProduct r_vec (Hperp.mulVec r_vec)
                ≤ 2 * η * (matOpNorm Hperp * vecNormSq r_vec) :=
                  mul_le_mul_of_nonneg_left (abs_le.mp h).2 (by linarith)
              _ ≤ 2 * η * ((lam0 / 16) * vecNormSq r_vec) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHperp_op (vecNormSq_nonneg _)) (by linarith)
              _ = η * lam0 / 8 * vecNormSq r_vec := by ring
          have h3 : -2 * ∑ i : Fin n, r_vec i * errVec i ≤
              η * lam0 / 4 * vecNormSq r_vec := by
            have := (abs_le.mp herr_inner).1
            have := mul_le_mul_of_nonneg_right herr_bd (vecNorm_nonneg r_vec)
            nlinarith [vecNorm_sq r_vec]
          have h4 : vecNormSq (fun i => u (k + 1) i - u k i) ≤
              η * lam0 / 16 * vecNormSq r_vec :=
            hstep_sq.trans (mul_le_mul_of_nonneg_right hη_sq (vecNormSq_nonneg r_vec))
          rw [hexp]; nlinarith [vecNormSq_nonneg r_vec]
        have hih := ih k (by omega)
        calc vecNormSq (fun i => y i - u (k + 1) i)
            ≤ (1 - η * lam0 / 2) * vecNormSq r_vec := hstep_contr
          _ ≤ (1 - η * lam0 / 2) * ((1 - η * lam0 / 2) ^ k * vecNormSq (fun i => y i - u 0 i)) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
          _ = (1 - η * lam0 / 2) ^ (k + 1) * vecNormSq (fun i => y i - u 0 i) := by ring
  intro k
  have h := hmain k
  have hsw1 : vecNormSq (fun i => nnPred (gdIter x y a0 η W0 k) a0 (x i) - y i) =
      vecNormSq (fun i => y i - u k i) := by
    unfold vecNormSq u; apply Finset.sum_congr rfl; intro i _; ring
  have hsw0 : vecNormSq (fun i => nnPred W0 a0 (x i) - y i) =
      vecNormSq (fun i => y i - u 0 i) := by
    unfold vecNormSq u gdIter; apply Finset.sum_congr rfl; intro i _; ring
  rwa [hsw1, hsw0]

-- Claim 12 (Lemma A.2): linear convergence for joint gradient flow (handles countable crossings)
theorem prove_claim_12 : claim_12 := by
  intro n d m x y W0 a0 W a t hn _ hm ht hlam hode hmin
  let lam0 := minEig (gramInf x)
  let L : ℝ → ℝ := fun s =>
    Real.exp (lam0 * s) * vecNormSq (fun i => y i - nnPred (W s) (a s) (x i))
  have hcont_W : ∀ r k, ContinuousOn (fun s => W s r k) (Set.Icc 0 t) := fun r k s hs =>
    ((hasDerivWithinAt_pi.mp (hode.2.2 s hs.1 r).1) k).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hcont_a : ∀ r, ContinuousOn (fun s => a s r) (Set.Icc 0 t) := fun r s hs =>
    (hode.2.2 s hs.1 r).2.continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hcont_u : ∀ i, ContinuousOn (fun s => nnPred (W s) (a s) (x i)) (Set.Icc 0 t) := fun i => by
    unfold nnPred vecDot
    exact continuousOn_const.mul (contOn_sum Finset.univ fun r _ =>
      (hcont_a r).mul (continuous_max.comp_continuousOn
        ((contOn_sum Finset.univ fun k _ => (hcont_W r k).mul continuousOn_const).prodMk continuousOn_const)))
  have hcont_L : ContinuousOn L (Set.Icc 0 t) := by
    unfold L vecNormSq
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (contOn_sum Finset.univ fun i _ => (continuousOn_const.sub (hcont_u i)).pow 2)
  let S : Set ℝ := ⋃ r : Fin m, ⋃ i : Fin n,
    { s ∈ Set.Ico 0 t | vecDot (W s r) (x i) = 0 ∧
      vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) < 0 }
  have hS_ct : S.Countable := Set.countable_iUnion fun r => Set.countable_iUnion fun i =>
    countable_neg_crossings
      (fun s hs => by
        unfold vecDot
        exact hd_sum Finset.univ fun k _ =>
          (((hasDerivWithinAt_pi.mp (hode.2.2 s hs.1 r).1) k).mono (Set.Ici_subset_Ici.mpr hs.1)).mul_const (x i k))
      (contOn_sum Finset.univ fun k _ => (hcont_W r k).mul continuousOn_const)
  have hderiv_L : ∀ s ∈ Set.Ico 0 t, s ∉ S →
      ∃ d0 : ℝ, d0 ≤ 0 ∧ HasDerivWithinAt L d0 (Set.Ici s) s := by
    intro s hs hs_not
    have hrelu_d : ∀ r i, HasDerivWithinAt (fun τ => relu (vecDot (W τ r) (x i)))
        (reluInd (vecDot (W s r) (x i)) * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i))
        (Set.Ici s) s := by
      intro r i
      have hdot_d : HasDerivWithinAt (fun τ => vecDot (W τ r) (x i))
          (vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)) (Set.Ici s) s := by
        unfold vecDot
        exact hd_sum Finset.univ fun k _ =>
          (((hasDerivWithinAt_pi.mp (hode.2.2 s hs.1 r).1) k).mono (Set.Ici_subset_Ici.mpr hs.1)).mul_const (x i k)
      obtain ⟨g, hg01, hgne, hgd⟩ := hasDerivWithinAt_relu_comp hdot_d
      by_cases hz : vecDot (W s r) (x i) = 0
      · have hnot_neg : ¬ vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) < 0 := fun hlt =>
          hs_not (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨i, hs, hz, hlt⟩⟩)
        have hv_nn : 0 ≤ vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) := le_of_not_gt hnot_neg
        by_cases hv0 : vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) = 0
        · simpa [hv0] using hgd
        · have hv_pos : 0 < vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) :=
            lt_of_le_of_ne hv_nn (Ne.symm hv0)
          have hslope : Filter.Tendsto (slope (fun τ => vecDot (W τ r) (x i)) s)
              (nhdsWithin s (Set.Ioi s)) (nhds (vecDot (fun k => -gradW x y (a s) (W s) r k) (x i))) :=
            (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp (hdot_d.mono Set.Ioi_subset_Ici_self)
          have hev_oi : ∀ᶠ τ in nhdsWithin s (Set.Ioi s), 0 < vecDot (W τ r) (x i) := by
            filter_upwards [hslope.eventually (lt_mem_nhds hv_pos), self_mem_nhdsWithin] with τ hτ hτs
            simp only [slope_def_field, hz, sub_zero] at hτ
            exact (div_pos_iff_of_pos_right (sub_pos.mpr hτs)).mp hτ
          have hev : ∀ᶠ τ in nhdsWithin s (Set.Ici s), relu (vecDot (W τ r) (x i)) = vecDot (W τ r) (x i) :=
            mem_nhdsWithin_Ici_of_Ioi (by simp [relu, hz])
              (by filter_upwards [hev_oi] with τ hτ; simp [relu, max_eq_left (le_of_lt hτ)])
          have := hdot_d.congr_of_eventuallyEq hev (by simp [relu, hz])
          simpa [reluInd, hz] using this
      · rwa [hgne hz] at hgd
    have hu_d : ∀ i : Fin n, HasDerivWithinAt (fun τ => nnPred (W τ) (a τ) (x i))
        (∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) *
          (gramMatJoint x (W s) (a s) i j +
            (m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j))))
        (Set.Ici s) s := by
      intro i
      unfold nnPred
      have hraw := (hd_sum Finset.univ fun r _ =>
        ((hode.2.2 s hs.1 r).2.mono (Set.Ici_subset_Ici.mpr hs.1)).mul (hrelu_d r i)).const_mul
        (Real.sqrt (m : ℝ))⁻¹
      refine hraw.congr_deriv ?_
      have hsq_m : (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
      have hpart1 : (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
          a s r * (reluInd (vecDot (W s r) (x i)) * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)) =
          ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) * gramMatJoint x (W s) (a s) i j := by
        calc _ = (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, ∑ j : Fin n,
                (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) *
                  ((a s r) ^ 2 * reluInd (vecDot (W s r) (x i)) * reluInd (vecDot (W s r) (x j))) *
                  vecDot (x i) (x j)) := by
              congr 1; apply Finset.sum_congr rfl; intro r _
              have hinner : vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) =
                  ∑ j : Fin n, (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) * a s r *
                    reluInd (vecDot (W s r) (x j)) * vecDot (x i) (x j)) := by
                change ∑ k : Fin d, -gradW x y (a s) (W s) r k * x i k = _
                unfold gradW
                simp_rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro j _
                change _ = (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) * a s r *
                  reluInd (vecDot (W s r) (x j)) * ∑ k : Fin d, x i k * x j k)
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _; ring
              rw [hinner, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = _ := by
              rw [Finset.sum_comm, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.mul_sum, ← mul_assoc, hsq_m]
              unfold gramMatJoint
              simp only [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro r _
              unfold reluInd; split_ifs <;> simp_all <;> ring
      have hpart2 : (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
          (-gradA x y (W s) (a s) r) * relu (vecDot (W s r) (x i)) =
          ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) *
            ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j))) := by
        unfold gradA
        simp_rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [← hsq_m]; ring
      calc (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
              ((-gradA x y (W s) (a s) r) * relu (vecDot (W s r) (x i)) +
                a s r * (reluInd (vecDot (W s r) (x i)) *
                  vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)))
          = (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
              (-gradA x y (W s) (a s) r) * relu (vecDot (W s r) (x i)) +
            (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
              a s r * (reluInd (vecDot (W s r) (x i)) *
                vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)) := by
            rw [Finset.sum_add_distrib, mul_add]
        _ = _ := by
          rw [hpart1, hpart2, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          change (y j - nnPred (W s) (a s) (x j)) * ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j))) +
              (y j - nnPred (W s) (a s) (x j)) * gramMatJoint x (W s) (a s) i j =
              (y j - nnPred (W s) (a s) (x j)) * (gramMatJoint x (W s) (a s) i j +
              (m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j)))
          ring
    have hv_d : HasDerivWithinAt (fun τ => vecNormSq (fun i => y i - nnPred (W τ) (a τ) (x i)))
        (-2 * (dotProduct (fun i => y i - nnPred (W s) (a s) (x i))
            ((gramMatJoint x (W s) (a s)).mulVec (fun i => y i - nnPred (W s) (a s) (x i))) +
          ∑ i : Fin n, ∑ j : Fin n, (y i - nnPred (W s) (a s) (x i)) * (y j - nnPred (W s) (a s) (x j)) *
            ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j)))))
        (Set.Ici s) s := by
      unfold vecNormSq
      have hraw := hd_sum Finset.univ fun i _ =>
        ((hasDerivWithinAt_const s (Set.Ici s) (y i)).sub (hu_d i)).pow 2
      refine hraw.congr_deriv ?_
      unfold dotProduct Matrix.mulVec
      apply Eq.trans (b := ∑ i : Fin n,
          ((-2) * ∑ j : Fin n, (y i - nnPred (W s) (a s) (x i)) * (y j - nnPred (W s) (a s) (x j)) *
              gramMatJoint x (W s) (a s) i j +
          (-2) * ∑ j : Fin n, (y i - nnPred (W s) (a s) (x i)) * (y j - nnPred (W s) (a s) (x j)) *
              ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j)))))
      · apply Finset.sum_congr rfl; intro i _
        let ri : ℝ := y i - nnPred (W s) (a s) (x i)
        let Hterm : Fin n → ℝ := fun j => gramMatJoint x (W s) (a s) i j
        let Gterm : Fin n → ℝ := fun j => (m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j))
        change (2 : ℝ) * ri ^ (2 - 1) * (0 - ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) * (Hterm j + Gterm j)) =
          (-2) * ∑ j : Fin n, ri * (y j - nnPred (W s) (a s) (x j)) * Hterm j +
          (-2) * ∑ j : Fin n, ri * (y j - nnPred (W s) (a s) (x j)) * Gterm j
        have hpow : ri ^ (2 - 1) = ri := by simp
        rw [hpow, zero_sub, mul_neg,
          show -(2 * ri * ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) * (Hterm j + Gterm j)) =
            (-2) * (ri * ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) * (Hterm j + Gterm j)) by ring,
          Finset.mul_sum]
        have hsplit : ∑ j : Fin n, ri * ((y j - nnPred (W s) (a s) (x j)) * (Hterm j + Gterm j)) =
            ∑ j : Fin n, ri * (y j - nnPred (W s) (a s) (x j)) * Hterm j +
            ∑ j : Fin n, ri * (y j - nnPred (W s) (a s) (x j)) * Gterm j := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hsplit, mul_add]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        congr 1; congr 1
        · apply Finset.sum_congr rfl; intro i _
          change _ = (y i - nnPred (W s) (a s) (x i)) * ∑ j : Fin n, gramMatJoint x (W s) (a s) i j * (y j - nnPred (W s) (a s) (x j))
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hexp_d : HasDerivWithinAt (fun τ => Real.exp (lam0 * τ))
        (lam0 * Real.exp (lam0 * s)) (Set.Ici s) s := by
      have h1 : HasDerivWithinAt (fun τ => lam0 * τ) lam0 (Set.Ici s) s :=
        ((hasDerivWithinAt_id s (Set.Ici s)).const_mul lam0).congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    refine ⟨_, ?_, hexp_d.mul hv_d⟩
    have hqH := (minEig_ge_iff hn (gramMatJoint x (W s) (a s)) (lam0 / 2)).mp
      (hmin s hs.1 (le_of_lt hs.2)) (fun i => y i - nnPred (W s) (a s) (x i))
    have hqG := gramG_quad_nonneg hm x (W s) (fun i => y i - nnPred (W s) (a s) (x i))
    nlinarith [Real.exp_pos (lam0 * s)]
  have hle := antitoneOn_of_right_deriv_nonpos_countable hS_ct hcont_L hderiv_L t ⟨ht, le_rfl⟩
  simp only [L, mul_zero, Real.exp_zero, one_mul, hode.1, hode.2.1] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-lam0 * t)))
  calc vecNormSq (fun i => y i - nnPred (W t) (a t) (x i))
      = Real.exp (-lam0 * t) * (Real.exp (lam0 * t) * vecNormSq (fun i => y i - nnPred (W t) (a t) (x i))) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-lam0 * t) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) := hmul

-- Claim 13 (Lemma A.3): stability of joint Gram matrix under (R_w, R_a)
theorem prove_claim_13 : claim_13 := by
  intro n d m x δ hn _ hm hδ0 hδ1 hx hlam
  let lam0 := minEig (gramInf x)
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let Rw := jointRw n lam0 δ
  let Ra := jointRa n lam0
  have hRw_nn : 0 ≤ Rw := by unfold Rw jointRw; positivity
  have hRa_nn : 0 ≤ Ra := by unfold Ra jointRa; positivity
  let thresh : ℝ := if n = 1 then lam0 / 16 else lam0 / 8
  have hthresh_pos : 0 < thresh := by unfold thresh; split_ifs <;> positivity
  have htight : (wInitLaw m d).real { W0 |
      (∑ i : Fin n, ∑ j : Fin n, (m : ℝ)⁻¹ * ∑ r : Fin m,
        if |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw then (1 : ℝ) else 0) < thresh } ≥ 1 - δ := by
    let tf : (Fin m → Fin d → ℝ) → ℝ := fun W0 =>
      ∑ i : Fin n, ∑ j : Fin n, (m : ℝ)⁻¹ * ∑ r : Fin m,
        if |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw then (1 : ℝ) else 0
    have hind_int : ∀ (i j : Fin n) (r : Fin m),
        Integrable (fun W0 : Fin m → Fin d → ℝ =>
          if |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw then (1 : ℝ) else 0) (wInitLaw m d) ∧
        ∫ W0, (if |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw then (1 : ℝ) else 0) ∂(wInitLaw m d) ≤
          if i = j then 2 * Rw / Real.sqrt (2 * Real.pi) else 4 * Rw / Real.sqrt (2 * Real.pi) := by
      intro i j r
      let s : Set (Fin m → Fin d → ℝ) := { W0 | |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw }
      have hmi : MeasurableSet { W0 : Fin m → Fin d → ℝ | |vecDot (W0 r) (x i)| ≤ Rw } :=
        measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs measurable_const
      have hmj : MeasurableSet { W0 : Fin m → Fin d → ℝ | |vecDot (W0 r) (x j)| ≤ Rw } :=
        measurableSet_le ((measurable_vecDot_right (x j)).comp (measurable_pi_apply r)).abs measurable_const
      have hs_meas : MeasurableSet s := hmi.union hmj
      have hfun : (fun W0 : Fin m → Fin d → ℝ =>
          if |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw then (1 : ℝ) else 0) =
          Set.indicator s (fun _ => (1 : ℝ)) := by funext W0; simp [s, Set.indicator]
      rw [hfun]
      refine ⟨(integrable_const (1 : ℝ)).indicator hs_meas, ?_⟩
      rw [show (fun _ : Fin m → Fin d → ℝ => (1 : ℝ)) = 1 from rfl, integral_indicator_one hs_meas]
      have hprob_l : ∀ l : Fin n, (wInitLaw m d).real { W0 | |vecDot (W0 r) (x l)| ≤ Rw } ≤
          2 * Rw / Real.sqrt (2 * Real.pi) := fun l => by
        have hmp := measurePreserving_eval (fun _ : Fin m => stdGauss d) r
        have hm_sub : MeasurableSet { w : Fin d → ℝ | |vecDot w (x l)| ≤ Rw } :=
          measurableSet_le (measurable_vecDot_right (x l)).abs measurable_const
        rw [show { W0 : Fin m → Fin d → ℝ | |vecDot (W0 r) (x l)| ≤ Rw } =
            (fun W0 => W0 r) ⁻¹' { w | |vecDot w (x l)| ≤ Rw } from rfl,
          Measure.real, ← Measure.map_apply hmp.measurable hm_sub, show Measure.map (Function.eval r) (wInitLaw m d) = stdGauss d from hmp.map_eq]
        exact stdGauss_prob_abs_le (x l) (hx l) hRw_nn
      by_cases hij : i = j
      · subst hij; simp only [ite_true]
        have hs_eq : s = { W0 | |vecDot (W0 r) (x i)| ≤ Rw } := by ext W0; simp [s]
        rw [hs_eq]; exact hprob_l i
      · simp only [hij, ite_false]
        calc (wInitLaw m d).real s
            ≤ (wInitLaw m d).real { W0 | |vecDot (W0 r) (x i)| ≤ Rw } +
              (wInitLaw m d).real { W0 | |vecDot (W0 r) (x j)| ≤ Rw } := measureReal_union_le _ _
          _ ≤ 2 * Rw / Real.sqrt (2 * Real.pi) + 2 * Rw / Real.sqrt (2 * Real.pi) :=
              add_le_add (hprob_l i) (hprob_l j)
          _ = 4 * Rw / Real.sqrt (2 * Real.pi) := by ring
    have hint_tf : Integrable tf (wInitLaw m d) :=
      integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
        (integrable_finsetSum Finset.univ fun r _ => (hind_int i j r).1).const_mul _
    have hexp_tf : ∫ W0, tf W0 ∂(wInitLaw m d) ≤
        if n = 1 then lam0 * δ / 16 else lam0 * δ / 8 := by
      unfold tf
      rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
        (integrable_finsetSum Finset.univ fun r _ => (hind_int i j r).1).const_mul _]
      calc _ = ∑ i : Fin n, ∑ j : Fin n, (m : ℝ)⁻¹ * ∑ r : Fin m,
              ∫ W0, (if |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw then (1 : ℝ) else 0)
                ∂(wInitLaw m d) := by
            apply Finset.sum_congr rfl; intro i _
            rw [integral_finsetSum Finset.univ fun j _ => (integrable_finsetSum Finset.univ fun r _ => (hind_int i j r).1).const_mul _]
            apply Finset.sum_congr rfl; intro j _
            rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ => (hind_int i j r).1]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              (if i = j then 2 * Rw / Real.sqrt (2 * Real.pi) else 4 * Rw / Real.sqrt (2 * Real.pi)) := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro j _
            have hsum := (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => (hind_int i j r).2)
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
            exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq
              (by field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)])
        _ ≤ if n = 1 then lam0 * δ / 16 else lam0 * δ / 8 := by
            by_cases hn_eq : n = 1
            · subst hn_eq; simp only [ite_true, Fin.sum_univ_one]
              simp only [Rw, jointRw, Nat.cast_one, one_pow, mul_one]
              field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
              linarith [hlam]
            · simp only [hn_eq, ite_false]
              calc ∑ i : Fin n, ∑ j : Fin n,
                    (if i = j then 2 * Rw / Real.sqrt (2 * Real.pi) else 4 * Rw / Real.sqrt (2 * Real.pi))
                  ≤ ∑ _i : Fin n, ∑ _j : Fin n, (4 * Rw / Real.sqrt (2 * Real.pi)) :=
                    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                      split_ifs
                      · exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
                      · exact le_rfl
                _ = 4 * (n : ℝ) ^ 2 * Rw / Real.sqrt (2 * Real.pi) := by simp; ring
                _ = lam0 * δ / 8 := by simp only [Rw, jointRw]; field_simp; ring
    have hdiv_le : (∫ W0, tf W0 ∂(wInitLaw m d)) / thresh ≤ δ := by
      refine (div_le_div_of_nonneg_right hexp_tf (le_of_lt hthresh_pos)).trans_eq ?_
      unfold thresh; have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam; split_ifs <;> field_simp [hlam_ne]
    exact markov_prob_lt hint_tf (ae_of_all _ fun W0 =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num))
      hthresh_pos hdiv_le
  -- Lift good set to initLaw = wInitLaw × aInitLaw intersected with {∀ r, a0 r = 1 ∨ a0 r = -1}
  let GoodW : Set (Fin m → Fin d → ℝ) := { W0 |
    (∑ i : Fin n, ∑ j : Fin n, (m : ℝ)⁻¹ * ∑ r : Fin m,
      if |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw then (1 : ℝ) else 0) < thresh }
  let GoodA : Set (Fin m → ℝ) := { a0 | ∀ r : Fin m, a0 r = 1 ∨ a0 r = -1 }
  have hGoodW_meas : MeasurableSet GoodW := measurableSet_lt
    (meas_sum Finset.univ fun i _ => meas_sum Finset.univ fun j _ =>
      measurable_const.mul (meas_sum Finset.univ fun r _ =>
        Measurable.ite
          ((measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs measurable_const).union
            (measurableSet_le ((measurable_vecDot_right (x j)).comp (measurable_pi_apply r)).abs measurable_const))
          measurable_const measurable_const)) measurable_const
  have hprob : (initLaw m d).real (GoodW ×ˢ GoodA) ≥ 1 - δ := by
    rw [initLaw, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hA1 : (aInitLaw m) GoodA = 1 := by
      have hae : ∀ᵐ a0 ∂(aInitLaw m), a0 ∈ GoodA := aInitLaw_ae m
      have h0 : (aInitLaw m) GoodAᶜ = 0 := ae_iff.mp hae
      have hA_eq : GoodA = ⋂ r : Fin m, ({ a0 : Fin m → ℝ | a0 r = 1 } ∪ { a0 : Fin m → ℝ | a0 r = -1 }) := by
        ext a0; simp [GoodA]
      have hmA : MeasurableSet GoodA := by
        rw [hA_eq]
        exact MeasurableSet.iInter fun r : Fin m =>
          (measurableSet_eq_fun (measurable_pi_apply r) measurable_const).union
          (measurableSet_eq_fun (measurable_pi_apply r) measurable_const)
      have hsum := measure_add_measure_compl (μ := aInitLaw m) hmA
      rw [h0, add_zero, measure_univ] at hsum; exact hsum
    rw [hA1, ENNReal.toReal_one, mul_one]; exact htight
  refine hprob.trans (measureReal_mono ?_)
  rintro ⟨W0, a0⟩ ⟨hW0, ha0⟩ W' a' hclW hclA
  have hclW' : ∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ Rw := fun r => by
    have : vecNorm (fun k => W0 r k - W' r k) = vecNorm (fun k => W' r k - W0 r k) := by
      unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro k _; ring
    rw [this]; exact hclW r
  let Hmid : Matrix (Fin n) (Fin n) ℝ := gramMat x W'
  have h1 : matOpNorm (Hmid - gramMatJoint x W0 a0) < thresh := by
    refine ((matOpNorm_le_sum_abs hn _).trans ?_).trans_lt hW0
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have habs_dot : |vecDot (x i) (x j)| ≤ 1 := by
      have h := abs_vecDot_le (x i) (x j)
      rw [vecNorm, hx i, Real.sqrt_one, vecNorm, hx j, Real.sqrt_one, mul_one] at h; exact h
    have ha1 : ∀ r : Fin m, (a0 r) ^ 2 = 1 := fun r => by rcases ha0 r with h | h <;> ((try dsimp only at h); rw [h]; norm_num)
    have heq : (Hmid - gramMatJoint x W0 a0) i j = (m : ℝ)⁻¹ * vecDot (x i) (x j) *
        ∑ r : Fin m, ((if 0 ≤ vecDot (W' r) (x i) ∧ 0 ≤ vecDot (W' r) (x j) then (1 : ℝ) else 0) -
          (if 0 ≤ vecDot (W0 r) (x i) ∧ 0 ≤ vecDot (W0 r) (x j) then (1 : ℝ) else 0)) := by
      change Hmid i j - gramMatJoint x W0 a0 i j = _
      unfold Hmid gramMat gramMatJoint; simp_rw [ha1, one_mul]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left habs_dot (inv_nonneg.mpr (Nat.cast_nonneg m)))
      (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg m))
    apply Finset.sum_le_sum; intro r _
    by_cases hfl : |vecDot (W0 r) (x i)| ≤ Rw ∨ |vecDot (W0 r) (x j)| ≤ Rw
    · simp only [hfl, ite_true]; split_ifs <;> norm_num
    · push_neg at hfl
      have hsame : ∀ l : Fin n, Rw < |vecDot (W0 r) (x l)| →
          ((0 ≤ vecDot (W' r) (x l)) ↔ (0 ≤ vecDot (W0 r) (x l))) := fun l hl => by
        have hd : |vecDot (W0 r) (x l) - vecDot (W' r) (x l)| ≤ Rw := by
          rw [← vecDot_sub_left]
          calc _ ≤ vecNorm (fun k => W0 r k - W' r k) * vecNorm (x l) := abs_vecDot_le _ _
            _ = vecNorm (fun k => W0 r k - W' r k) := by rw [vecNorm_eq_one_of_sq (hx l), mul_one]
            _ ≤ Rw := hclW' r
        have hsub := abs_le.mp hd
        exact (lt_abs.mp hl).elim
          (fun hp => iff_of_true (by linarith) (by linarith))
          (fun hneg => iff_of_false (by linarith) (by linarith))
      simp only [not_le.mpr hfl.1, not_le.mpr hfl.2, or_self, ite_false, hsame i hfl.1, hsame j hfl.2, sub_self, abs_zero, le_rfl]
  have h2 : matOpNorm (gramMatJoint x W' a' - Hmid) ≤ (n : ℝ) * (2 * Ra + Ra ^ 2) := by
    refine (matOpNorm_le_frob hn _).trans ?_
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc ∑ i : Fin n, ∑ j : Fin n, ((gramMatJoint x W' a' - Hmid) i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * Ra + Ra ^ 2) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          have he : |(gramMatJoint x W' a' - Hmid) i j| ≤ 2 * Ra + Ra ^ 2 := by
            have habs_dot : |vecDot (x i) (x j)| ≤ 1 := by
              have h := abs_vecDot_le (x i) (x j)
              rw [vecNorm, hx i, Real.sqrt_one, vecNorm, hx j, Real.sqrt_one, mul_one] at h; exact h
            have heq : (gramMatJoint x W' a' - Hmid) i j = (m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r : Fin m, ((a' r) ^ 2 - 1) *
                  (if 0 ≤ vecDot (W' r) (x i) ∧ 0 ≤ vecDot (W' r) (x j) then (1 : ℝ) else 0) := by
              change gramMatJoint x W' a' i j - Hmid i j = _
              unfold Hmid gramMat gramMatJoint; rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; apply Finset.sum_congr rfl; intro r _; ring
            rw [heq, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
            calc _ ≤ (m : ℝ)⁻¹ * 1 * ∑ r : Fin m, (2 * Ra + Ra ^ 2) := by
                  apply mul_le_mul (mul_le_mul_of_nonneg_left habs_dot (inv_nonneg.mpr (Nat.cast_nonneg m)))
                    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_))
                    (abs_nonneg _) (by positivity)
                  rw [abs_mul]
                  have ha_sq : |(a' r) ^ 2 - 1| ≤ 2 * Ra + Ra ^ 2 := by
                    have h0 : (a0 r) ^ 2 = 1 := by rcases ha0 r with h | h <;> ((try dsimp only at h); rw [h]; norm_num)
                    have hf : (a' r) ^ 2 - 1 = (a' r - a0 r) * (a' r - a0 r + 2 * a0 r) := by rw [← h0]; ring
                    have h2a0 : |2 * a0 r| = 2 := by rcases ha0 r with h | h <;> ((try dsimp only at h); rw [h]; norm_num)
                    rw [hf, abs_mul]
                    calc _ ≤ |a' r - a0 r| * (|a' r - a0 r| + |2 * a0 r|) :=
                          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
                      _ ≤ Ra * (Ra + 2) := by rw [h2a0]; nlinarith [hclA r, abs_nonneg (a' r - a0 r)]
                      _ = 2 * Ra + Ra ^ 2 := by ring
                  split_ifs <;> simp [ha_sq] <;> nlinarith
              _ = 2 * Ra + Ra ^ 2 := by
                  rw [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)]
          nlinarith [sq_abs ((gramMatJoint x W' a' - Hmid) i j), abs_nonneg ((gramMatJoint x W' a' - Hmid) i j)]
      _ = ((n : ℝ) * (2 * Ra + Ra ^ 2)) ^ 2 := by simp; ring
  have htot_lt : thresh + (n : ℝ) * (2 * Ra + Ra ^ 2) ≤ lam0 / 4 := by
    by_cases hn_eq : n = 1
    · subst hn_eq
      simp only [thresh, ite_true, Ra, jointRa, Nat.cast_one, one_pow, mul_one, one_mul]
      nlinarith [sq_nonneg lam0]
    · simp only [thresh, hn_eq, ite_false, Ra, jointRa]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        have : 2 ≤ n := by omega
        exact_mod_cast this
      have hterm1 : (n : ℝ) * (2 * (lam0 / (16 * (n : ℝ) ^ 2))) = lam0 / (8 * (n : ℝ)) := by field_simp; ring
      have hterm2 : (n : ℝ) * ((lam0 / (16 * (n : ℝ) ^ 2)) ^ 2) = lam0 ^ 2 / (256 * (n : ℝ) ^ 3) := by
        field_simp; ring
      have hle1 : lam0 / (8 * (n : ℝ)) ≤ lam0 / 16 :=
        div_le_div_of_nonneg_left (le_of_lt hlam) (by norm_num) (by linarith)
      have hle2 : lam0 ^ 2 / (256 * (n : ℝ) ^ 3) ≤ lam0 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [show (8 : ℝ) ≤ (n : ℝ) ^ 3 by nlinarith]
      linarith
  have hsplit : gramMatJoint x W' a' - gramMatJoint x W0 a0 =
      (gramMatJoint x W' a' - Hmid) + (Hmid - gramMatJoint x W0 a0) := by ext i j; simp
  have hop_lt : matOpNorm (gramMatJoint x W' a' - gramMatJoint x W0 a0) < lam0 / 4 := by
    rw [hsplit]
    exact (matOpNorm_add_le hn _ _).trans_lt (by linarith)
  refine ⟨le_of_lt hop_lt, fun hH0 => ?_⟩
  have hweyl := minEig_sub_ge hn (gramMatJoint x W0 a0) (gramMatJoint x W' a')
  linarith

-- Claim 14 (Lemma A.4): weight drift bound in joint training
theorem prove_claim_14 : claim_14 := by
  intro n d m x y W0 a0 W a t hn hd hm ht hx ha0 hlam hode lam0 hmin ha_close r
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbd := vecNorm_sub_le_of_deriv_exp_clean (d := d) (f := fun s => W s r)
    (f' := fun s k => -gradW x y (a s) (W s) r k)
    (A := 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ))
    (lam := lam0 / 2) ht (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _)) (Real.sqrt_nonneg _)) (by linarith [hlam])
    (fun s hs => (hode.2.2 s hs.1 r).1)
    (fun s hs => by
      have hneg : vecNorm (fun k => -gradW x y (a s) (W s) r k) = vecNorm (gradW x y (a s) (W s) r) := by
        unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro k _; ring
      rw [hneg]
      have ha_abs : |a s r| ≤ 2 := by
        have h0 : |a0 r| = 1 := by rcases ha0 r with h | h <;> simp [h]
        have hRa : jointRa n lam0 ≤ 1 := by
          unfold jointRa; rw [div_le_one (by positivity)]; nlinarith
        have h1 := ha_close s hs.1 hs.2 r
        have h2 : |a s r| ≤ |a s r - a0 r| + |a0 r| := by simpa using abs_add_le (a s r - a0 r) (a0 r)
        linarith
      have hloss := prove_claim_12 n d m x y W0 a0 W a s hn hd hm hs.1 hlam hode
        (fun τ hτ1 hτ2 => hmin τ hτ1 (hτ2.trans hs.2))
      have hsqrt_l : vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) ≤
          Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) := by
        have := Real.sqrt_le_sqrt hloss
        rw [Real.sqrt_mul (le_of_lt (Real.exp_pos _)),
          show Real.exp (-lam0 * s) = (Real.exp (-(lam0 / 2) * s)) ^ 2 by
            rw [← Real.exp_nat_mul]; congr 1; ring,
          Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at this
        exact this
      have hg := gradW_vecNorm_le hm x y (a s) (W s) r hx
      calc vecNorm (gradW x y (a s) (W s) r)
          ≤ 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) / Real.sqrt (m : ℝ) :=
            hg.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_abs (Real.sqrt_nonneg _))
                (vecNorm_nonneg _)) (Real.sqrt_nonneg _))
        _ ≤ 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ) *
              Real.exp (-(lam0 / 2) * s) := by
            have := mul_le_mul_of_nonneg_left hsqrt_l (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ))
            have h2 := div_le_div_of_nonneg_right this (Real.sqrt_nonneg (m : ℝ))
            exact h2.trans_eq (by ring))
  have heq : (2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ)) /
      (lam0 / 2) = jointRwPrime n m lam0 y (fun i => nnPred W0 a0 (x i)) := by
    unfold jointRwPrime; field_simp; ring
  rw [hode.1] at hbd; rwa [heq] at hbd

-- Claim 15 (Lemma A.5): output-layer drift bound in joint training
theorem prove_claim_15 : claim_15 := by
  intro n d m x δ hn hd hm hδ0 hδ1 hx hlam
  let lam0 := minEig (gramInf x)
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let thr : ℝ := 3 * Real.sqrt (Real.log ((m * n : ℝ) / δ))
  have hlog_ge : Real.log 2 ≤ Real.log ((m * n : ℝ) / δ) :=
    Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ hδ0]; nlinarith)
  have hlog_pos : 0 < Real.log ((m * n : ℝ) / δ) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog_ge
  let Bad : Set (Fin m → Fin d → ℝ) :=
    ⋃ i : Fin n, ⋃ r : Fin m, { W0 | thr < |vecDot (W0 r) (x i)| }
  have hBad_meas : MeasurableSet Bad := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun r =>
    measurableSet_lt measurable_const ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs
  have hBad_prob : (wInitLaw m d).real Bad ≤ δ := by
    calc (wInitLaw m d).real Bad
        ≤ ∑ i : Fin n, ∑ r : Fin m, (wInitLaw m d).real { W0 | thr < |vecDot (W0 r) (x i)| } :=
          (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _i : Fin n, ∑ _r : Fin m, (2 * Real.exp (-thr ^ 2 / 2)) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro r _
          have hmp := measurePreserving_eval (fun _ : Fin m => stdGauss d) r
          have hms : MeasurableSet { w : Fin d → ℝ | thr < |vecDot w (x i)| } :=
            measurableSet_lt measurable_const (measurable_vecDot_right (x i)).abs
          rw [show { W0 : Fin m → Fin d → ℝ | thr < |vecDot (W0 r) (x i)| } =
              (fun W0 => W0 r) ⁻¹' { w | thr < |vecDot w (x i)| } from rfl,
            Measure.real, ← Measure.map_apply hmp.measurable hms]; rw [show Measure.map (Function.eval r) (wInitLaw m d) = stdGauss d from hmp.map_eq]
          exact stdGauss_prob_abs_gt (x i) (hx i) (by positivity)
      _ = 2 * ((m * n : ℝ)) * Real.exp (-(9 / 2 : ℝ) * Real.log ((m * n : ℝ) / δ)) := by
          have hsq : -thr ^ 2 / 2 = -(9 / 2 : ℝ) * Real.log ((m * n : ℝ) / δ) := by
            simp only [thr, mul_pow, Real.sq_sqrt (le_of_lt hlog_pos)]; ring
          rw [hsq]; simp; ring
      _ ≤ δ := by
          have hexp_le : Real.exp (-(9 / 2 : ℝ) * Real.log ((m * n : ℝ) / δ)) ≤
              (δ / (m * n : ℝ)) ^ 4 := by
            have h1 : -(9 / 2 : ℝ) * Real.log ((m * n : ℝ) / δ) ≤
                -4 * Real.log ((m * n : ℝ) / δ) := by linarith
            refine (Real.exp_le_exp.mpr h1).trans_eq ?_
            rw [show -4 * Real.log ((m * n : ℝ) / δ) = (4 : ℕ) * (-Real.log ((m * n : ℝ) / δ)) by norm_num,
              Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
          calc 2 * (m * n : ℝ) * Real.exp (-(9 / 2 : ℝ) * Real.log ((m * n : ℝ) / δ))
              ≤ 2 * (m * n : ℝ) * (δ / (m * n : ℝ)) ^ 4 :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = δ * (2 * (δ / (m * n : ℝ)) ^ 3) := by field_simp
            _ ≤ δ * 1 := by
                apply mul_le_mul_of_nonneg_left _ (le_of_lt hδ0)
                have hfrac : δ / (m * n : ℝ) ≤ 1 / 2 := by
                  rw [div_le_iff₀ (by positivity)]; nlinarith
                have : (δ / (m * n : ℝ)) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := by
                  nlinarith [sq_nonneg (δ / (m * n : ℝ)), div_nonneg (le_of_lt hδ0) (by positivity : 0 ≤ (m * n : ℝ))]
                linarith
            _ = δ := mul_one _
  have hGood_prob : (wInitLaw m d).real Badᶜ ≥ 1 - δ := by
    rw [measureReal_compl hBad_meas, probReal_univ]; linarith
  refine hGood_prob.trans (measureReal_mono ?_)
  intro W0 hW0 y a0 W a t ht _ hode hmin hW_close r
  have hbound : ∀ i : Fin n, ∀ r' : Fin m, |vecDot (W0 r') (x i)| ≤ thr := fun i r' => by
    by_contra hgt; push_neg at hgt
    exact hW0 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨r', hgt⟩⟩)
  have hRw_le : jointRw n lam0 δ ≤ Real.sqrt (Real.log ((m * n : ℝ) / δ)) := by
    have h1 : jointRw n lam0 δ ≤ 1 / 2 := by
      unfold jointRw
      have hpi : Real.sqrt (2 * Real.pi) ≤ 4 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      rw [div_le_iff₀ (by positivity)]
      have hnum : Real.sqrt (2 * Real.pi) * lam0 * δ ≤ 4 * (1 / 2) * (1 / 2) :=
        mul_le_mul (mul_le_mul hpi hlam_le (le_of_lt hlam) (by norm_num)) (by linarith : δ ≤ 1 / 2) (le_of_lt hδ0) (by norm_num)
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      linarith
    have h2 : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log ((m * n : ℝ) / δ)) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hlog_pos)]
      have hln2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      linarith
    linarith
  have hbd := abs_sub_le_of_deriv_exp (f := fun s => a s r)
    (f' := fun s => -gradA x y (W s) (a s) r)
    (A := 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) *
      Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ))
    (lam := lam0 / 2) ht (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by linarith [hlam])
    (fun s hs => (hode.2.2 s hs.1 r).2)
    (fun s hs => by
      rw [abs_neg]; unfold gradA
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hloss := prove_claim_12 n d m x y W0 a0 W a s hn hd hm hs.1 hlam hode
        (fun τ hτ1 hτ2 => hmin τ hτ1 (hτ2.trans hs.2))
      have hsqrt_l : vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) ≤
          Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) := by
        have := Real.sqrt_le_sqrt hloss
        rw [Real.sqrt_mul (le_of_lt (Real.exp_pos _)),
          show Real.exp (-lam0 * s) = (Real.exp (-(lam0 / 2) * s)) ^ 2 by
            rw [← Real.exp_nat_mul]; congr 1; ring,
          Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at this
        exact this
      have hsum : |∑ i : Fin n, (nnPred (W s) (a s) (x i) - y i) * relu (vecDot (W s r) (x i))| ≤
          4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
            Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) := by
        calc _ ≤ ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| * |vecDot (W s r) (x i)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (by
                have hr := relu_le_abs (vecDot (W s r) (x i))
                rw [abs_of_nonneg hr.1]; exact hr.2) (abs_nonneg _)
          _ ≤ ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ))) := by
              apply Finset.sum_le_sum; intro i _
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hdiff : |vecDot (W s r) (x i) - vecDot (W0 r) (x i)| ≤ jointRw n lam0 δ := by
                rw [← vecDot_sub_left]
                calc _ ≤ vecNorm (fun k => W s r k - W0 r k) * vecNorm (x i) := abs_vecDot_le _ _
                  _ = vecNorm (fun k => W s r k - W0 r k) := by rw [vecNorm_eq_one_of_sq (hx i), mul_one]
                  _ ≤ jointRw n lam0 δ := hW_close s hs.1 hs.2 r
              have htri : |vecDot (W s r) (x i)| ≤
                  |vecDot (W s r) (x i) - vecDot (W0 r) (x i)| + |vecDot (W0 r) (x i)| := by
                simpa using abs_add_le (vecDot (W s r) (x i) - vecDot (W0 r) (x i)) (vecDot (W0 r) (x i))
              have hb := hbound i r
              simp only [thr] at hb
              linarith
          _ = 4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ 4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) :=
              mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_vecNorm _) (by positivity)
          _ = _ := by ring
      calc (Real.sqrt (m : ℝ))⁻¹ * _
          ≤ (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
              Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) *
              Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ) *
              Real.exp (-(lam0 / 2) * s) := by
            have := mul_le_mul_of_nonneg_left hsqrt_l
              (by positivity : 0 ≤ (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                Real.sqrt (n : ℝ)))
            linarith [show (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) =
              (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * Real.sqrt (n : ℝ)) *
                vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) by ring,
              show (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * Real.sqrt (n : ℝ)) *
                (Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - nnPred W0 a0 (x i))) =
              4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) *
                Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ) *
                Real.exp (-(lam0 / 2) * s) by ring])
  have heq : (4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) *
      Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ)) / (lam0 / 2) =
      jointRaPrime n m lam0 δ y (fun i => nnPred W0 a0 (x i)) := by
    unfold jointRaPrime; field_simp; ring
  rw [hode.2.1] at hbd; rwa [heq] at hbd

-- Claim 16 (Lemma A.6): continuous bootstrap induction for joint gradient flow
theorem prove_claim_16 : claim_16 := by
  intro n d m x y W0 a0 W a δ hn hd hm hδ0 hδ1 hx ha0 hlam lam0 u0 _ hball hbound hode hRw_lt hRa_lt
  let Rw := jointRw n lam0 δ
  let Ra := jointRa n lam0
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRw_pos : 0 < Rw := by unfold Rw jointRw; positivity
  have hRa_pos : 0 < Ra := by unfold Ra jointRa; positivity
  have hlog_pos : 0 < Real.log ((m * n : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; nlinarith)
  have hRw_le : Rw ≤ Real.sqrt (Real.log ((m * n : ℝ) / δ)) := by
    have h1 : Rw ≤ 1 / 2 := by
      unfold Rw jointRw
      have hpi : Real.sqrt (2 * Real.pi) ≤ 4 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      rw [div_le_iff₀ (by positivity)]
      have hnum : Real.sqrt (2 * Real.pi) * lam0 * δ ≤ 4 * (1 / 2) * (1 / 2) :=
        mul_le_mul (mul_le_mul hpi hlam_le (le_of_lt hlam) (by norm_num)) (by linarith : δ ≤ 1 / 2) (le_of_lt hδ0) (by norm_num)
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      linarith
    have h2 : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log ((m * n : ℝ) / δ)) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hlog_pos)]
      have hge : Real.log 2 ≤ Real.log ((m * n : ℝ) / δ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; nlinarith)
      linarith [Real.log_two_gt_d9]
    linarith
  let Bad : Set ℝ := { s : ℝ | 0 ≤ s ∧
    ((∃ r : Fin m, Rw ≤ vecNorm (fun k => W s r k - W0 r k)) ∨
      (∃ r : Fin m, Ra ≤ |a s r - a0 r|)) }
  have hall_close : ∀ s : ℝ, 0 ≤ s →
      (∀ r : Fin m, vecNorm (fun k => W s r k - W0 r k) ≤ Rw) ∧
      (∀ r : Fin m, |a s r - a0 r| ≤ Ra) := by
    by_contra hnot
    simp only [not_forall, not_and] at hnot
    obtain ⟨sb, hsb_nn, hsb⟩ := hnot
    have hBad_ne : Bad.Nonempty := ⟨sb, hsb_nn, by
      by_cases h1 : ∀ r : Fin m, vecNorm (fun k => W sb r k - W0 r k) ≤ Rw
      · have h2 := hsb h1; push_neg at h2; obtain ⟨r, hr⟩ := h2; right; exact ⟨r, le_of_lt hr⟩
      · push_neg at h1; obtain ⟨r, hr⟩ := h1; left; exact ⟨r, le_of_lt hr⟩⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun s hs => hs.1⟩
    have hcont_W : ∀ r : Fin m, ContinuousOn (fun s => vecNorm (fun k => W s r k - W0 r k)) (Set.Ici 0) :=
      fun r => Real.continuous_sqrt.comp_continuousOn (contOn_sum Finset.univ fun k _ =>
        (ContinuousOn.sub (fun s hs => ((hasDerivWithinAt_pi.mp (hode.2.2 s hs r).1) k).continuousWithinAt) continuousOn_const).pow 2)
    have hcont_a : ∀ r : Fin m, ContinuousOn (fun s => |a s r - a0 r|) (Set.Ici 0) :=
      fun r => (ContinuousOn.sub (fun s hs => (hode.2.2 s hs r).2.continuousWithinAt) continuousOn_const).abs
    have hBad_closed : IsClosed Bad := by
      have : Bad = (⋃ r : Fin m, { s : ℝ | 0 ≤ s ∧ Rw ≤ vecNorm (fun k => W s r k - W0 r k) }) ∪
          (⋃ r : Fin m, { s : ℝ | 0 ≤ s ∧ Ra ≤ |a s r - a0 r| }) := by
        ext s; simp [Bad, and_or_left]
      rw [this]
      exact (isClosed_iUnion_of_finite fun r =>
          (hcont_W r).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).union
        (isClosed_iUnion_of_finite fun r =>
          (hcont_a r).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
    let t0 : ℝ := sInf Bad
    have ht0_mem : t0 ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have ht0_nn : 0 ≤ t0 := ht0_mem.1
    have hle_t0 : ∀ s ∈ Set.Icc 0 t0,
        (∀ r : Fin m, vecNorm (fun k => W s r k - W0 r k) ≤ Rw) ∧
        (∀ r : Fin m, |a s r - a0 r| ≤ Ra) := by
      intro s hs
      have hsub_lim : ∀ (f : ℝ → ℝ) (c : ℝ), ContinuousOn f (Set.Ici 0) → f 0 < c →
          (∀ τ, 0 ≤ τ → τ < t0 → f τ < c) → ∀ τ ∈ Set.Icc 0 t0, f τ ≤ c := by
        intro f c hf hf0 hlt τ hτ
        by_cases hτt : τ = t0
        · subst hτt
          by_cases ht00 : t0 = 0
          · rw [ht00]; exact le_of_lt hf0
          · have ht0p : 0 < t0 := lt_of_le_of_ne ht0_nn (Ne.symm ht00)
            have htend : Filter.Tendsto (fun k : ℕ => max 0 (t0 - 1 / ((k : ℝ) + 1)))
                Filter.atTop (nhdsWithin t0 (Set.Ici 0)) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
                (Filter.Eventually.of_forall fun k => Set.mem_Ici.mpr (le_max_left 0 (t0 - 1 / ((k : ℝ) + 1))))
              have h1 := (tendsto_const_nhds (x := t0)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              have hm := (tendsto_const_nhds (x := (0 : ℝ))).max h1
              simpa [max_eq_right (le_of_lt ht0p)] using hm
            exact le_of_tendsto ((hf.continuousWithinAt ht0_nn).tendsto.comp htend)
              (Filter.Eventually.of_forall fun k => le_of_lt (hlt _ (le_max_left _ _)
                (max_lt ht0p (by
                  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                  linarith))))
        · exact le_of_lt (hlt τ hτ.1 (lt_of_le_of_ne hτ.2 hτt))
      constructor
      · intro r
        exact hsub_lim _ Rw (hcont_W r) (by simp [hode.1, vecNorm, vecNormSq, hRw_pos])
          (fun τ hτ0 hτt => by
            by_contra hge; push_neg at hge
            linarith [csInf_le hBad_bdd ⟨hτ0, Or.inl ⟨r, hge⟩⟩]) s hs
      · intro r
        exact hsub_lim _ Ra (hcont_a r) (by simp [hode.2.1, hRa_pos])
          (fun τ hτ0 hτt => by
            by_contra hge; push_neg at hge
            linarith [csInf_le hBad_bdd ⟨hτ0, Or.inr ⟨r, hge⟩⟩]) s hs
    have hmin_t0 : ∀ s, 0 ≤ s → s ≤ t0 → minEig (gramMatJoint x (W s) (a s)) ≥ lam0 / 2 :=
      fun s hs1 hs2 => le_of_lt (hball (W s) (a s) (hle_t0 s ⟨hs1, hs2⟩).1 (hle_t0 s ⟨hs1, hs2⟩).2).2
    have hdrift_W : ∀ r : Fin m, vecNorm (fun k => W t0 r k - W0 r k) ≤ jointRwPrime n m lam0 y u0 :=
      fun r => prove_claim_14 n d m x y W0 a0 W a t0 hn hd hm ht0_nn hx ha0 hlam hode
        hmin_t0 (fun s hs1 hs2 => (hle_t0 s ⟨hs1, hs2⟩).2) r
    have hdrift_a : ∀ r : Fin m, |a t0 r - a0 r| ≤ jointRaPrime n m lam0 δ y u0 := fun r => by
      have hbd := abs_sub_le_of_deriv_exp (f := fun s => a s r)
        (f' := fun s => -gradA x y (W s) (a s) r)
        (A := 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) *
          Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ))
        (lam := lam0 / 2) ht0_nn (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by linarith [hlam])
        (fun s hs => (hode.2.2 s hs.1 r).2)
        (fun s hs => by
          rw [abs_neg]; unfold gradA
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          have hloss := prove_claim_12 n d m x y W0 a0 W a s hn hd hm hs.1 hlam hode
            (fun τ hτ1 hτ2 => hmin_t0 τ hτ1 (hτ2.trans hs.2))
          have hsqrt_l : vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) ≤
              Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - u0 i) := by
            have := Real.sqrt_le_sqrt hloss
            rw [Real.sqrt_mul (le_of_lt (Real.exp_pos _)),
              show Real.exp (-lam0 * s) = (Real.exp (-(lam0 / 2) * s)) ^ 2 by
                rw [← Real.exp_nat_mul]; congr 1; ring,
              Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at this
            exact this
          have hsum : |∑ i : Fin n, (nnPred (W s) (a s) (x i) - y i) * relu (vecDot (W s r) (x i))| ≤
              4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) := by
            calc _ ≤ ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| * |vecDot (W s r) (x i)| := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                  rw [abs_mul, abs_sub_comm]
                  exact mul_le_mul_of_nonneg_left (by
                    have hr := relu_le_abs (vecDot (W s r) (x i))
                    rw [abs_of_nonneg hr.1]; exact hr.2) (abs_nonneg _)
              _ ≤ ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ))) := by
                  apply Finset.sum_le_sum; intro i _
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  have hdiff : |vecDot (W s r) (x i) - vecDot (W0 r) (x i)| ≤ Rw := by
                    rw [← vecDot_sub_left]
                    calc _ ≤ vecNorm (fun k => W s r k - W0 r k) * vecNorm (x i) := abs_vecDot_le _ _
                      _ = vecNorm (fun k => W s r k - W0 r k) := by rw [vecNorm_eq_one_of_sq (hx i), mul_one]
                      _ ≤ Rw := (hle_t0 s hs).1 r
                  have htri : |vecDot (W s r) (x i)| ≤
                      |vecDot (W s r) (x i) - vecDot (W0 r) (x i)| + |vecDot (W0 r) (x i)| := by
                    simpa using abs_add_le (vecDot (W s r) (x i) - vecDot (W0 r) (x i)) (vecDot (W0 r) (x i))
                  linarith [hbound i r]
              _ = 4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| := by
                  rw [← Finset.sum_mul, mul_comm]
              _ ≤ 4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                    (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) :=
                  mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_vecNorm _) (by positivity)
              _ = _ := by ring
          calc (Real.sqrt (m : ℝ))⁻¹ * _
              ≤ (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                  Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ ≤ 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) *
                  Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ) *
                  Real.exp (-(lam0 / 2) * s) := by
                have := mul_le_mul_of_nonneg_left hsqrt_l
                  (by positivity : 0 ≤ (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                    Real.sqrt (n : ℝ)))
                linarith [show (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                    Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) =
                  (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * Real.sqrt (n : ℝ)) *
                    vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) by ring,
                  show (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * Real.sqrt (n : ℝ)) *
                    (Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - u0 i)) =
                  4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) *
                    Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ) *
                    Real.exp (-(lam0 / 2) * s) by ring])
      rw [hode.2.1] at hbd
      exact hbd.trans_eq (by unfold jointRaPrime; field_simp; ring)
    rcases ht0_mem.2 with ⟨r0, hr0⟩ | ⟨r0, hr0⟩
    · linarith [hdrift_W r0]
    · linarith [hdrift_a r0]
  intro t ht
  have hmin_all : ∀ s, 0 ≤ s → s ≤ t → minEig (gramMatJoint x (W s) (a s)) ≥ lam0 / 2 :=
    fun s hs1 _ => le_of_lt (hball (W s) (a s) (hall_close s hs1).1 (hall_close s hs1).2).2
  refine ⟨hmin_all t ht le_rfl,
    fun r => prove_claim_14 n d m x y W0 a0 W a t hn hd hm ht hx ha0 hlam hode
      hmin_all (fun s hs1 _ => (hall_close s hs1).2) r,
    fun r => ?_,
    prove_claim_12 n d m x y W0 a0 W a t hn hd hm ht hlam hode hmin_all⟩
  have hbd := abs_sub_le_of_deriv_exp (f := fun s => a s r)
    (f' := fun s => -gradA x y (W s) (a s) r)
    (A := 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) *
      Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ))
    (lam := lam0 / 2) ht (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by linarith [hlam])
    (fun s hs => (hode.2.2 s hs.1 r).2)
    (fun s hs => by
      rw [abs_neg]; unfold gradA
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hloss := prove_claim_12 n d m x y W0 a0 W a s hn hd hm hs.1 hlam hode
        (fun τ hτ1 hτ2 => hmin_all τ hτ1 (hτ2.trans hs.2))
      have hsqrt_l : vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) ≤
          Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - u0 i) := by
        have := Real.sqrt_le_sqrt hloss
        rw [Real.sqrt_mul (le_of_lt (Real.exp_pos _)),
          show Real.exp (-lam0 * s) = (Real.exp (-(lam0 / 2) * s)) ^ 2 by
            rw [← Real.exp_nat_mul]; congr 1; ring,
          Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at this
        exact this
      have hsum : |∑ i : Fin n, (nnPred (W s) (a s) (x i) - y i) * relu (vecDot (W s r) (x i))| ≤
          4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
            Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) := by
        calc _ ≤ ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| * |vecDot (W s r) (x i)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (by
                have hr := relu_le_abs (vecDot (W s r) (x i))
                rw [abs_of_nonneg hr.1]; exact hr.2) (abs_nonneg _)
          _ ≤ ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ))) := by
              apply Finset.sum_le_sum; intro i _
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hdiff : |vecDot (W s r) (x i) - vecDot (W0 r) (x i)| ≤ Rw := by
                rw [← vecDot_sub_left]
                calc _ ≤ vecNorm (fun k => W s r k - W0 r k) * vecNorm (x i) := abs_vecDot_le _ _
                  _ = vecNorm (fun k => W s r k - W0 r k) := by rw [vecNorm_eq_one_of_sq (hx i), mul_one]
                  _ ≤ Rw := (hall_close s hs.1).1 r
              have htri : |vecDot (W s r) (x i)| ≤
                  |vecDot (W s r) (x i) - vecDot (W0 r) (x i)| + |vecDot (W0 r) (x i)| := by
                simpa using abs_add_le (vecDot (W s r) (x i) - vecDot (W0 r) (x i)) (vecDot (W0 r) (x i))
              linarith [hbound i r]
          _ = 4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ 4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) :=
              mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_vecNorm _) (by positivity)
          _ = _ := by ring
      calc (Real.sqrt (m : ℝ))⁻¹ * _
          ≤ (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
              Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) *
              Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ) *
              Real.exp (-(lam0 / 2) * s) := by
            have := mul_le_mul_of_nonneg_left hsqrt_l
              (by positivity : 0 ≤ (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                Real.sqrt (n : ℝ)))
            linarith [show (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) *
                Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) =
              (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * Real.sqrt (n : ℝ)) *
                vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) by ring,
              show (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log ((m * n : ℝ) / δ)) * Real.sqrt (n : ℝ)) *
                (Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - u0 i)) =
              4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) *
                Real.sqrt (Real.log ((m * n : ℝ) / δ)) / Real.sqrt (m : ℝ) *
                Real.exp (-(lam0 / 2) * s) by ring])
  rw [hode.2.1] at hbd
  exact hbd.trans_eq (by unfold jointRaPrime; field_simp; ring)

-- Claim 7 (Theorem 3.3, MAIN): linear convergence of gradient flow training both layers
theorem prove_claim_7 : claim_7 := by
  intro C hC
  let c : ℝ := max 512 (20000000 * (C ^ 2 + 1) / (2 * Real.pi))
  refine ⟨c, by positivity, ?_⟩
  intro n d m x y δ hn hd hm hδ0 hδ1 hx hy hlam hm_ge
  let lam0 := minEig (gramInf x)
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc_ge512 : 512 ≤ c := le_max_left _ _
  have hlog_md_pos : 0 < Real.log ((m : ℝ) / δ) := Real.log_pos (by rw [one_lt_div hδ0]; nlinarith)
  have hm_ge_n : (n : ℝ) ≤ (m : ℝ) := by
    have hlog_ge : 1 / 2 ≤ Real.log ((m : ℝ) / δ) := by
      have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (m : ℝ) / δ by rw [le_div_iff₀ hδ0]; nlinarith)
      linarith [Real.log_two_gt_d9]
    have h1 : (n : ℝ) ≤ 512 * (n : ℝ) ^ 6 * (1 / 2) / ((1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 3) := by
      have hn6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by simpa using pow_le_pow_of_ge_one hn1 (by omega : 1 ≤ 6)
      have heq : 512 * (n : ℝ) ^ 6 * (1 / 2) / ((1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 3) = 32768 * (n : ℝ) ^ 6 := by ring
      linarith
    have h2 : 512 * (n : ℝ) ^ 6 * (1 / 2) / ((1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 3) ≤
        c * (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / (lam0 ^ 4 * δ ^ 3) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul (mul_le_mul hc_ge512 le_rfl (by positivity) (by positivity)) hlog_ge (by norm_num) (by positivity)
      · positivity
      · exact mul_le_mul (pow_le_pow_left₀ (le_of_lt hlam) hlam_le 4) (pow_le_pow_left₀ (le_of_lt hδ0) hδ1 3) (by positivity) (by norm_num)
    linarith
  let Rw : ℝ := Real.sqrt (2 * Real.pi) * lam0 * δ / (128 * (n : ℝ) ^ 2)
  let Ra : ℝ := lam0 / (32 * (n : ℝ) ^ 2)
  let B : ℝ := 4 * (n : ℝ) * (C ^ 2 + 1) / δ
  let thr : ℝ := 3 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ))
  -- 4 measurable bad events (each prob <= δ/4)
  let G1 : Set (Fin m → Fin d → ℝ) :=
    ⋃ i : Fin n, ⋃ j : Fin n, { W0 | lam0 / (4 * (n : ℝ)) ≤ |gramMat x W0 i j - gramInf x i j| }
  have hm_lem31 : (m : ℝ) ≥ 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) := by
    have hlog_le : Real.log ((n : ℝ) / (δ / 4)) ≤ 4 * Real.log ((m : ℝ) / δ) := by
      have hcmp : (n : ℝ) / (δ / 4) ≤ ((m : ℝ) / δ) ^ 4 := by
        have hinv2 : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
        have hinv1 : (1 : ℝ) ≤ 1 / δ := by linarith
        have h4 : (4 : ℝ) ≤ (1 / δ) ^ 2 := by nlinarith
        have hm14 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by simpa using pow_le_pow_of_ge_one hm1 (by omega : 1 ≤ 4)
        have hd34 : (1 / δ) ^ 3 ≤ (1 / δ) ^ 4 := pow_le_pow_of_ge_one hinv1 (by omega)
        calc (n : ℝ) / (δ / 4) = 4 * (n : ℝ) * (1 / δ) := by ring
          _ ≤ ((1 / δ) ^ 2) * (m : ℝ) * (1 / δ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h4 hm_ge_n (by positivity) (by positivity)) (by positivity)
          _ = (m : ℝ) * (1 / δ) ^ 3 := by ring
          _ ≤ (m : ℝ) ^ 4 * (1 / δ) ^ 4 := mul_le_mul hm14 hd34 (by positivity) (by positivity)
          _ = ((m : ℝ) / δ) ^ 4 := by ring
      exact (Real.log_le_log (by positivity) hcmp).trans_eq (by rw [Real.log_pow]; norm_num)
    have h1 : (n : ℝ) ^ 2 / lam0 ^ 2 * (4 * Real.log ((m : ℝ) / δ)) ≤
        4 * ((n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / (lam0 ^ 4 * δ ^ 3)) := by
      rw [show (n : ℝ) ^ 2 / lam0 ^ 2 * (4 * Real.log ((m : ℝ) / δ)) =
          4 * ((n : ℝ) ^ 2 * Real.log ((m : ℝ) / δ) / lam0 ^ 2) by ring]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hn26 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 6 := pow_le_pow_of_ge_one hn1 (by omega)
      have hlam2 : lam0 ^ 2 ≤ 1 := by nlinarith
      have hδ3 : δ ^ 3 ≤ 1 := by
        have := pow_le_pow_left₀ (le_of_lt hδ0) (by linarith : δ ≤ 1) 3
        simpa using this
      have hden : lam0 ^ 4 * δ ^ 3 ≤ lam0 ^ 2 := by
        have hl4 : lam0 ^ 4 ≤ lam0 ^ 2 := by
          have := mul_le_mul_of_nonneg_left hlam2 (sq_nonneg lam0)
          linarith
        exact (mul_le_mul hl4 hδ3 (by positivity) (sq_nonneg lam0)).trans_eq (mul_one _)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hn26 (le_of_lt hlog_md_pos))
        (by positivity) hden
    have h2 : 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) ≤
        96 * ((n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / (lam0 ^ 4 * δ ^ 3)) := by
      have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 24 * ((n : ℝ) ^ 2 / lam0 ^ 2))
      linarith
    have hpos : 0 < (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / (lam0 ^ 4 * δ ^ 3) := by positivity
    calc _ ≤ 96 * ((n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / (lam0 ^ 4 * δ ^ 3)) := h2
      _ ≤ c * (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / (lam0 ^ 4 * δ ^ 3) := by
          have := mul_le_mul_of_nonneg_right (by linarith [hc_ge512] : (96 : ℝ) ≤ c) (le_of_lt hpos)
          exact this.trans_eq (by ring)
      _ ≤ (m : ℝ) := hm_ge
  let G2 : Set (Fin m → Fin d → ℝ) := { W0 | lam0 / 8 ≤ flipSum x W0 Rw }
  let G3 : Set (Fin m → Fin d → ℝ) := ⋃ i : Fin n, ⋃ r : Fin m, { W0 | thr < |vecDot (W0 r) (x i)| }
  let G4 : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    { p | B ≤ vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) }
  let G5 : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    { p | ¬ (∀ r : Fin m, p.2 r = 1 ∨ p.2 r = -1) }
  have hmG1 : MeasurableSet G1 := measurable_gramMat_bad x (lam0 / (4 * (n : ℝ)))
  have hmG2 : MeasurableSet G2 := measurableSet_le measurable_const (by
    have : (fun W0 => flipSum x W0 Rw) = fun W0 => (2 * (n : ℝ) / (m : ℝ)) *
        ∑ i : Fin n, ∑ r : Fin m, if |vecDot (W0 r) (x i)| ≤ Rw then (1 : ℝ) else 0 :=
      funext fun W0 => flipSum_diag_def x W0 Rw
    rw [this]
    exact measurable_const.mul (meas_sum Finset.univ fun i _ => meas_sum Finset.univ fun r _ =>
      Measurable.ite (measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs
        measurable_const) measurable_const measurable_const))
  have hmG3 : MeasurableSet G3 := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun r =>
    measurableSet_lt measurable_const ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)).abs
  have hmG4 : MeasurableSet G4 := measurableSet_le measurable_const (measurable_initErrSq x y)
  have hG1_p : (wInitLaw m d).real G1 ≤ δ / 4 := by
    have hbad : (wInitLaw m d).real G1 ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2) :=
      (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ =>
          gramMat_entry_conc hm x hx i j (by positivity))).trans_eq (by simp; ring))
    refine hbad.trans ?_
    have hlog_le : Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)) ≤ 3 * Real.log ((n : ℝ) / (δ / 4)) := by
      have hcmp : 2 * (n : ℝ) ^ 2 / (δ / 4) ≤ ((n : ℝ) / (δ / 4)) ^ 3 := by
        have hinv : (2 : ℝ) ≤ 1 / (δ / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
        calc 2 * (n : ℝ) ^ 2 / (δ / 4) = 2 * (n : ℝ) ^ 2 * (1 / (δ / 4)) := by ring
          _ ≤ (n : ℝ) ^ 3 * (1 / (δ / 4)) ^ 3 := by
              have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_of_ge_one hn1 (by omega)
              have h2 : (1 / (δ / 4)) ^ 2 ≤ (1 / (δ / 4)) ^ 3 := pow_le_pow_of_ge_one (by linarith) (by omega)
              calc 2 * (n : ℝ) ^ 2 * (1 / (δ / 4))
                  ≤ (n : ℝ) ^ 2 * (1 / (δ / 4)) ^ 2 := by have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (sq_nonneg (n : ℝ))) (by positivity : 0 ≤ 1 / (δ / 4)); linarith
                _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((n : ℝ) / (δ / 4)) ^ 3 := by ring
      exact (Real.log_le_log (by positivity) hcmp).trans_eq (by rw [Real.log_pow]; norm_num)
    have hexp_ge : Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)) ≤ 2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 := by
      have hcalc : 2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 = (m : ℝ) * (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by
        field_simp; ring
      rw [hcalc]
      refine hlog_le.trans ?_
      have := mul_le_mul_of_nonneg_right hm_lem31 (by positivity : 0 ≤ lam0 ^ 2 / (8 * (n : ℝ) ^ 2))
      linarith [show 24 * ((n : ℝ) ^ 2 / lam0 ^ 2) * Real.log ((n : ℝ) / (δ / 4)) *
        (lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) = 3 * Real.log ((n : ℝ) / (δ / 4)) by have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam; field_simp [hlam_ne, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]; ring]
    have he : Real.exp (-2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2) ≤ (δ / 4) / (2 * (n : ℝ) ^ 2) := by
      have := Real.exp_le_exp.mpr (by linarith : -2 * (m : ℝ) * (lam0 / (4 * (n : ℝ))) ^ 2 ≤
        -Real.log (2 * (n : ℝ) ^ 2 / (δ / 4)))
      rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at this
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp)
  have hG2_p : (wInitLaw m d).real G2 ≤ δ / 4 := by
    have ⟨hint, hexp⟩ := flipSum_integrable_and_exp hm x hx (by positivity : 0 ≤ Rw)
    have hcalc : 4 * (n : ℝ) ^ 2 * Rw / Real.sqrt (2 * Real.pi) / (lam0 / 8) = δ / 4 := by
      simp only [Rw]
      have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam
      field_simp [hlam_ne, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn), (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
      ring
    exact (markov_real hint (ae_of_all _ fun W0 => flipSum_nonneg x W0 Rw) (by positivity : 0 < lam0 / 8)).trans
      ((div_le_div_of_nonneg_right hexp (by positivity : 0 ≤ lam0 / 8)).trans_eq hcalc)
  have hG3_p : (wInitLaw m d).real G3 ≤ δ / 4 := by
    have hlog4_pos : 0 < Real.log (4 * (m : ℝ) * (n : ℝ) / δ) :=
      Real.log_pos (by rw [one_lt_div hδ0]; nlinarith)
    calc (wInitLaw m d).real G3
        ≤ ∑ i : Fin n, ∑ r : Fin m, (wInitLaw m d).real { W0 | thr < |vecDot (W0 r) (x i)| } :=
          (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _i : Fin n, ∑ _r : Fin m, (2 * Real.exp (-thr ^ 2 / 2)) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro r _
          have hmp := measurePreserving_eval (fun _ : Fin m => stdGauss d) r
          have hms : MeasurableSet { w : Fin d → ℝ | thr < |vecDot w (x i)| } :=
            measurableSet_lt measurable_const (measurable_vecDot_right (x i)).abs
          rw [show { W0 : Fin m → Fin d → ℝ | thr < |vecDot (W0 r) (x i)| } =
              (fun W0 => W0 r) ⁻¹' { w | thr < |vecDot w (x i)| } from rfl,
            Measure.real, ← Measure.map_apply hmp.measurable hms]; rw [show Measure.map (Function.eval r) (wInitLaw m d) = stdGauss d from hmp.map_eq]
          exact stdGauss_prob_abs_gt (x i) (hx i) (by positivity)
      _ = 2 * ((m * n : ℝ)) * Real.exp (-(9 / 2 : ℝ) * Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) := by
          have hsq : -thr ^ 2 / 2 = -(9 / 2 : ℝ) * Real.log (4 * (m : ℝ) * (n : ℝ) / δ) := by
            simp only [thr, mul_pow, Real.sq_sqrt (le_of_lt hlog4_pos)]; ring
          rw [hsq]; simp; ring
      _ ≤ δ / 4 := by
          have hexp_le : Real.exp (-(9 / 2 : ℝ) * Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) ≤
              (δ / (4 * (m : ℝ) * (n : ℝ))) ^ 4 := by
            refine (Real.exp_le_exp.mpr (by linarith : -(9 / 2 : ℝ) * Real.log (4 * (m : ℝ) * (n : ℝ) / δ) ≤
              -4 * Real.log (4 * (m : ℝ) * (n : ℝ) / δ))).trans_eq ?_
            rw [show -4 * Real.log (4 * (m : ℝ) * (n : ℝ) / δ) =
              (4 : ℕ) * (-Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) by norm_num,
              Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
          calc _ ≤ 2 * (m * n : ℝ) * (δ / (4 * (m : ℝ) * (n : ℝ))) ^ 4 :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = (δ / 4) * (2 * (δ / (4 * (m : ℝ) * (n : ℝ))) ^ 3) := by field_simp
            _ ≤ (δ / 4) * 1 := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hfrac : δ / (4 * (m : ℝ) * (n : ℝ)) ≤ 1 / 2 := by
                  rw [div_le_iff₀ (by positivity)]; nlinarith
                nlinarith [sq_nonneg (δ / (4 * (m : ℝ) * (n : ℝ))),
                  div_nonneg (le_of_lt hδ0) (by positivity : 0 ≤ 4 * (m : ℝ) * (n : ℝ))]
            _ = δ / 4 := mul_one _
  have hG4_p : (initLaw m d).real G4 ≤ δ / 4 := by
    have ⟨hexp, hint⟩ := initLaw_expected_sq_err_le hm x y C hC hx hy
    have hcalc : ((n : ℝ) * (C ^ 2 + 1)) / B = δ / 4 := by simp only [B]; field_simp [ne_of_gt hδ0, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    exact (markov_real hint (ae_of_all _ fun _ => vecNormSq_nonneg _) (by positivity : 0 < B)).trans
      ((div_le_div_of_nonneg_right hexp (by positivity : 0 ≤ B)).trans_eq hcalc)
  have hG5_p : (initLaw m d).real G5 = 0 := by
    have hae : ∀ᵐ p ∂(initLaw m d), ∀ r : Fin m, p.2 r = 1 ∨ p.2 r = -1 :=
      (measurePreserving_snd (μ := wInitLaw m d) (ν := aInitLaw m)).quasiMeasurePreserving.ae (aInitLaw_ae m)
    have h0 : (initLaw m d) G5 = 0 := ae_iff.mp hae
    simp [Measure.real, h0]
  let BadAll := (Prod.fst ⁻¹' G1) ∪ (Prod.fst ⁻¹' G2) ∪ (Prod.fst ⁻¹' G3) ∪ G4 ∪ G5
  have hmBadAll : MeasurableSet BadAll := by
    have hmG5 : MeasurableSet G5 := by
      have heq : G5 = (⋂ r : Fin m, ({ p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) | p.2 r = 1 } ∪
          { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) | p.2 r = -1 }))ᶜ := by
        ext p; simp only [G5, Set.mem_compl_iff, Set.mem_iInter, Set.mem_union, Set.mem_setOf_eq]
      rw [heq]
      exact (MeasurableSet.iInter fun r : Fin m =>
        (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_snd) measurable_const).union
        (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_snd) measurable_const)).compl
    exact ((((measurable_fst hmG1).union (measurable_fst hmG2)).union (measurable_fst hmG3)).union hmG4).union hmG5
  have hGood_p : (initLaw m d).real BadAllᶜ ≥ 1 - δ := by
    have hmp : MeasurePreserving Prod.fst (initLaw m d) (wInitLaw m d) := measurePreserving_fst
    have h1 : (initLaw m d).real (Prod.fst ⁻¹' G1) ≤ δ / 4 := by
      rw [Measure.real, hmp.measure_preimage hmG1.nullMeasurableSet]; exact hG1_p
    have h2 : (initLaw m d).real (Prod.fst ⁻¹' G2) ≤ δ / 4 := by
      rw [Measure.real, hmp.measure_preimage hmG2.nullMeasurableSet]; exact hG2_p
    have h3 : (initLaw m d).real (Prod.fst ⁻¹' G3) ≤ δ / 4 := by
      rw [Measure.real, hmp.measure_preimage hmG3.nullMeasurableSet]; exact hG3_p
    have hsum : (initLaw m d).real BadAll ≤ δ := by
      have hu := measureReal_union5_le (μ := initLaw m d) (Prod.fst ⁻¹' G1) (Prod.fst ⁻¹' G2) (Prod.fst ⁻¹' G3) G4 G5
      linarith
    rw [measureReal_compl hmBadAll, probReal_univ]; linarith
  refine hGood_p.trans (measureReal_mono ?_)
  rintro ⟨W0, a0⟩ hp
  simp only [Set.mem_compl_iff, BadAll, Set.mem_union, Set.mem_preimage, not_or] at hp
  obtain ⟨⟨⟨⟨hG1, hG2⟩, hG3⟩, hG4⟩, hG5⟩ := hp
  have ha0 : ∀ r : Fin m, a0 r = 1 ∨ a0 r = -1 := by by_contra h; exact hG5 h
  have hflip : flipSum x W0 Rw < lam0 / 8 := lt_of_not_ge hG2
  have hbound : ∀ i : Fin n, ∀ r : Fin m, |vecDot (W0 r) (x i)| ≤ thr := fun i r => by
    by_contra hgt; push_neg at hgt
    exact hG3 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨r, hgt⟩⟩)
  have hu0_lt : vecNormSq (fun i => y i - nnPred W0 a0 (x i)) < B := by
    have heq : vecNormSq (fun i => y i - nnPred W0 a0 (x i)) =
        vecNormSq (fun i => nnPred W0 a0 (x i) - y i) := by
      unfold vecNormSq; apply Finset.sum_congr rfl; intro i _; ring
    rw [heq]; exact lt_of_not_ge hG4
  have hH0 : minEig (gramMatJoint x W0 a0) ≥ 3 * lam0 / 4 := by
    have heq : gramMatJoint x W0 a0 = gramMat x W0 := by
      ext i j; unfold gramMatJoint gramMat
      have ha1 : ∀ r : Fin m, (a0 r) ^ 2 = 1 := fun r => by rcases ha0 r with h | h <;> ((try dsimp only at h); rw [h]; norm_num)
      simp_rw [ha1, one_mul]
    rw [heq]
    have hfrob : matOpNorm (gramMat x W0 - gramInf x) ≤ lam0 / 4 := by
      refine (matOpNorm_le_frob hn _).trans ?_
      apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
      calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (lam0 / (4 * (n : ℝ))) ^ 2 := by
            apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
            have hlt : |gramMat x W0 i j - gramInf x i j| < lam0 / (4 * (n : ℝ)) := by
              by_contra hge; push_neg at hge
              exact hG1 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hge⟩⟩)
            change (gramMat x W0 i j - gramInf x i j) ^ 2 ≤ (lam0 / (4 * (n : ℝ))) ^ 2
            rw [← sq_abs (gramMat x W0 i j - gramInf x i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hlt) 2
        _ = (lam0 / 4) ^ 2 := by simp; field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    linarith [minEig_sub_ge hn (gramInf x) (gramMat x W0)]
  -- Bound log(4*m*n/δ) <= 4*log(m/δ)
  have hlog4_le : Real.log (4 * (m : ℝ) * (n : ℝ) / δ) ≤ 4 * Real.log ((m : ℝ) / δ) := by
    have hcmp : 4 * (m : ℝ) * (n : ℝ) / δ ≤ ((m : ℝ) / δ) ^ 4 := by
      have hinv2 : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have hinv1 : (1 : ℝ) ≤ 1 / δ := by linarith
      have h4_le : (4 : ℝ) ≤ (1 / δ) ^ 2 := by nlinarith
      have hm24 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := pow_le_pow_of_ge_one hm1 (by omega)
      have hd34 : (1 / δ) ^ 3 ≤ (1 / δ) ^ 4 := pow_le_pow_of_ge_one hinv1 (by omega)
      calc 4 * (m : ℝ) * (n : ℝ) / δ = (4 * (1 / δ)) * ((m : ℝ) * (n : ℝ)) := by ring
        _ ≤ ((1 / δ) ^ 2 * (1 / δ)) * ((m : ℝ) * (m : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h4_le (by positivity))
              (mul_le_mul_of_nonneg_left hm_ge_n (by positivity)) (by positivity) (by positivity)
        _ = (m : ℝ) ^ 2 * (1 / δ) ^ 3 := by ring
        _ ≤ (m : ℝ) ^ 4 * (1 / δ) ^ 4 := mul_le_mul hm24 hd34 (by positivity) (by positivity)
        _ = ((m : ℝ) / δ) ^ 4 := by ring
    exact (Real.log_le_log (by positivity) hcmp).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog4_pos : 0 < Real.log (4 * (m : ℝ) * (n : ℝ) / δ) :=
    Real.log_pos (by
      rw [one_lt_div hδ0]
      have hmn : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by simpa using mul_le_mul hm1 hn1 (by norm_num) (by linarith)
      linarith)
  have hRw_le_sqrt : Rw ≤ Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) := by
    have h1 : Rw ≤ 1 / 2 := by
      unfold Rw
      have hpi : Real.sqrt (2 * Real.pi) ≤ 4 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      rw [div_le_iff₀ (by positivity)]
      have hnum : Real.sqrt (2 * Real.pi) * lam0 * δ ≤ 4 * (1 / 2) * (1 / 2) :=
        mul_le_mul (mul_le_mul hpi hlam_le (le_of_lt hlam) (by norm_num)) (by linarith : δ ≤ 1 / 2) (le_of_lt hδ0) (by norm_num)
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      linarith
    have h2 : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hlog4_pos)]
      have hge : Real.log 2 ≤ Real.log (4 * (m : ℝ) * (n : ℝ) / δ) :=
        Real.log_le_log (by norm_num) (by
          rw [le_div_iff₀ hδ0]
          have hmn : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by simpa using mul_le_mul hm1 hn1 (by norm_num) (by linarith)
          linarith)
      linarith [Real.log_two_gt_d9]
    linarith
  let RwP : ℝ := 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) /
    (Real.sqrt (m : ℝ) * lam0)
  let RaP : ℝ := 8 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) *
    Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) / (Real.sqrt (m : ℝ) * lam0)
  have hRwP_lt : RwP < Rw := by
    have hsq : RwP ^ 2 < Rw ^ 2 := by
      have h1 : RwP ^ 2 < 16 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) := by
        have heq : RwP ^ 2 = 16 * (n : ℝ) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) /
            ((m : ℝ) * lam0 ^ 2) := by
          simp only [RwP, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
            Real.sq_sqrt (Nat.cast_nonneg m), vecNorm_sq]; ring
        rw [heq]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hu0_lt (by positivity)) (by positivity)
      have h2 : 16 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) ≤ Rw ^ 2 := by
        rw [show 16 * (n : ℝ) * B / ((m : ℝ) * lam0 ^ 2) =
            64 * (n : ℝ) ^ 2 * (C ^ 2 + 1) / ((m : ℝ) * lam0 ^ 2 * δ) by simp only [B]; field_simp; ring,
          show Rw ^ 2 = 2 * Real.pi * lam0 ^ 2 * δ ^ 2 / (128 ^ 2 * (n : ℝ) ^ 4) by
            simp only [Rw, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hc_ge : 20000000 * (C ^ 2 + 1) / (2 * Real.pi) ≤ c := le_max_right _ _
        have hlog_ge : 1 / 2 ≤ Real.log ((m : ℝ) / δ) := by
          have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (m : ℝ) / δ by rw [le_div_iff₀ hδ0]; nlinarith)
          linarith [Real.log_two_gt_d9]
        have hm_low : (10000000 * (C ^ 2 + 1) / (2 * Real.pi)) * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) ≤ (m : ℝ) := by
          have := mul_le_mul (mul_le_mul_of_nonneg_right hc_ge (by positivity : 0 ≤ (n : ℝ) ^ 6))
            hlog_ge (by norm_num) (by positivity)
          have hdiv := div_le_div_of_nonneg_right this (by positivity : 0 ≤ lam0 ^ 4 * δ ^ 3)
          exact le_trans (by ring_nf; exact le_rfl) (hdiv.trans hm_ge)
        have hmul := mul_le_mul_of_nonneg_right hm_low
          (by positivity : 0 ≤ 2 * Real.pi * lam0 ^ 4 * δ ^ 3)
        have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam
        have hsimp : (10000000 * (C ^ 2 + 1) / (2 * Real.pi)) * (n : ℝ) ^ 6 / (lam0 ^ 4 * δ ^ 3) *
            (2 * Real.pi * lam0 ^ 4 * δ ^ 3) = 10000000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by
          field_simp [hlam_ne, ne_of_gt hδ0, ne_of_gt Real.pi_pos]
        rw [hsimp] at hmul
        have hle : 1048576 * (C ^ 2 + 1) * (n : ℝ) ^ 6 ≤ 10000000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by
          have : 0 ≤ (C ^ 2 + 1) * (n : ℝ) ^ 6 := by positivity
          linarith
        calc 64 * (n : ℝ) ^ 2 * (C ^ 2 + 1) * (128 ^ 2 * (n : ℝ) ^ 4)
            = 1048576 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := by ring
          _ ≤ 10000000 * (C ^ 2 + 1) * (n : ℝ) ^ 6 := hle
          _ ≤ (m : ℝ) * (2 * Real.pi * lam0 ^ 4 * δ ^ 3) := hmul
          _ = 2 * Real.pi * lam0 ^ 2 * δ ^ 2 * ((m : ℝ) * lam0 ^ 2 * δ) := by ring
      linarith
    have hRw_nn : 0 ≤ Rw := by unfold Rw; positivity
    exact lt_of_pow_lt_pow_left₀ 2 hRw_nn hsq
  have hRaP_lt : RaP < Ra := by
    have hsq : RaP ^ 2 < Ra ^ 2 := by
      have h1 : RaP ^ 2 < 64 * (n : ℝ) * B * Real.log (4 * (m : ℝ) * (n : ℝ) / δ) /
          ((m : ℝ) * lam0 ^ 2) := by
        have heq : RaP ^ 2 = 64 * (n : ℝ) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) *
            Real.log (4 * (m : ℝ) * (n : ℝ) / δ) / ((m : ℝ) * lam0 ^ 2) := by
          simp only [RaP, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
            Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (le_of_lt hlog4_pos), vecNorm_sq]; ring
        rw [heq]
        exact div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hu0_lt (by positivity)) hlog4_pos) (by positivity)
      have h2 : 64 * (n : ℝ) * B * Real.log (4 * (m : ℝ) * (n : ℝ) / δ) /
          ((m : ℝ) * lam0 ^ 2) ≤ Ra ^ 2 := by
        have hnum : 64 * (n : ℝ) * B * Real.log (4 * (m : ℝ) * (n : ℝ) / δ) ≤
            1024 * (n : ℝ) ^ 2 * (C ^ 2 + 1) * Real.log ((m : ℝ) / δ) / δ := by
          rw [show 64 * (n : ℝ) * B * Real.log (4 * (m : ℝ) * (n : ℝ) / δ) =
            256 * (n : ℝ) ^ 2 * (C ^ 2 + 1) * Real.log (4 * (m : ℝ) * (n : ℝ) / δ) / δ by
              simp only [B]; field_simp; ring]
          exact div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hlog4_le (by positivity : 0 ≤ 256 * (n : ℝ) ^ 2 * (C ^ 2 + 1)); linarith) (le_of_lt hδ0)
        refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
        rw [show Ra ^ 2 = lam0 ^ 2 / (1024 * (n : ℝ) ^ 4) by simp only [Ra]; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hc_ge : 20000000 * (C ^ 2 + 1) / (2 * Real.pi) ≤ c := le_max_right _ _
        have hc_gt : 1048576 * (C ^ 2 + 1) ≤ c := by
          have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
          have : 2500000 * (C ^ 2 + 1) ≤ 20000000 * (C ^ 2 + 1) / (2 * Real.pi) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          linarith
        have hmul := mul_le_mul_of_nonneg_right hm_ge (by positivity : 0 ≤ lam0 ^ 4 * δ ^ 3)
        have hlam_ne : lam0 ≠ 0 := ne_of_gt hlam
        have hsimp : c * (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / (lam0 ^ 4 * δ ^ 3) * (lam0 ^ 4 * δ ^ 3) =
            c * (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) := by field_simp [hlam_ne, ne_of_gt hδ0]
        rw [hsimp] at hmul
        have hLHS_eq : 1024 * (n : ℝ) ^ 2 * (C ^ 2 + 1) * Real.log ((m : ℝ) / δ) / δ *
            (1024 * (n : ℝ) ^ 4) =
            1048576 * (C ^ 2 + 1) * (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / δ := by ring
        rw [hLHS_eq, div_le_iff₀ hδ0]
        have hδ2 : δ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (le_of_lt hδ0) (by linarith : δ ≤ 1) 2
        have h1 : 1048576 * (C ^ 2 + 1) * ((n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ)) ≤
            c * ((n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_right hc_gt (by positivity)
        have hδ31 : δ ^ 3 ≤ δ := by
          have := mul_le_mul_of_nonneg_left hδ2 (le_of_lt hδ0)
          linarith
        have h2 : (m : ℝ) * lam0 ^ 4 * δ ^ 3 ≤ (m : ℝ) * lam0 ^ 4 * δ :=
          mul_le_mul_of_nonneg_left hδ31 (by positivity)
        linarith
      linarith
    have hRa_nn : 0 ≤ Ra := by unfold Ra; positivity
    exact lt_of_pow_lt_pow_left₀ 2 hRa_nn hsq
  -- Bootstrap joint trajectory with subgradient-safe Gram bound
  intro W a hode
  have hsubgrad_ok : ∀ (W' : Fin m → Fin d → ℝ) (a' : Fin m → ℝ),
      (∀ r : Fin m, vecNorm (fun k => W' r k - W0 r k) ≤ Rw) →
      (∀ r : Fin m, |a' r - a0 r| ≤ Ra) →
      ∀ g : Fin m → Fin n → ℝ,
        (∀ r i, (g r i = 0 ∨ g r i = 1) ∧ (vecDot (W' r) (x i) ≠ 0 → g r i = reluInd (vecDot (W' r) (x i)))) →
        ∀ v : Fin n → ℝ,
          (lam0 / 2) * vecNormSq v ≤
            ∑ i : Fin n, ∑ j : Fin n, v i * v j *
              ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r : Fin m, (a' r) ^ 2 * g r i * reluInd (vecDot (W' r) (x j))) := by
    intro W' a' hclW hclA g hg v
    let Hsub : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (m : ℝ)⁻¹ * vecDot (x i) (x j) *
        ∑ r : Fin m, (a' r) ^ 2 * g r i * reluInd (vecDot (W' r) (x j))
    have hclW' : ∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ Rw := fun r => by
      have : vecNorm (fun k => W0 r k - W' r k) = vecNorm (fun k => W' r k - W0 r k) := by
        unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro k _; ring
      rw [this]; exact hclW r
    have hop := gramMatJoint_sub_opNorm_le_flipSum hn hm x hx W0 W' a0 a' (fun r => (ha0 r).symm) hclW' hclA g
      (fun r i => (hg r i).1) (fun r i => (hg r i).2)
    have hRa_term : (n : ℝ) * (2 * Ra + Ra ^ 2) ≤ lam0 / 8 := by
      simp only [Ra]
      have h1 : (n : ℝ) * (2 * (lam0 / (32 * (n : ℝ) ^ 2))) = lam0 / (16 * (n : ℝ)) := by field_simp; ring
      have h2 : (n : ℝ) * (lam0 / (32 * (n : ℝ) ^ 2)) ^ 2 = lam0 ^ 2 / (1024 * (n : ℝ) ^ 3) := by
        field_simp; ring
      have hle1 : lam0 / (16 * (n : ℝ)) ≤ lam0 / 16 :=
        div_le_div_of_nonneg_left (le_of_lt hlam) (by norm_num) (by linarith)
      have hle2 : lam0 ^ 2 / (1024 * (n : ℝ) ^ 3) ≤ lam0 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [show (1 : ℝ) ≤ (n : ℝ) ^ 3 by nlinarith]
      linarith
    have hweyl := minEig_sub_ge hn (gramMatJoint x W0 a0) Hsub
    have hmin_ge : lam0 / 2 ≤ minEig Hsub := by linarith
    have hq_eq : (∑ i : Fin n, ∑ j : Fin n, v i * v j *
        ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
          ∑ r : Fin m, (a' r) ^ 2 * g r i * reluInd (vecDot (W' r) (x j)))) =
        dotProduct v (Hsub.mulVec v) := by
      unfold dotProduct Matrix.mulVec Hsub
      apply Finset.sum_congr rfl; intro i _
      change _ = v i * ∑ j : Fin n, ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
        ∑ r : Fin m, (a' r) ^ 2 * g r i * reluInd (vecDot (W' r) (x j))) * v j
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hq_eq]
    exact (minEig_ge_iff hn Hsub (lam0 / 2)).mp hmin_ge v
  have hloss_of_close : ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, (∀ r : Fin m, vecNorm (fun k => W s r k - W0 r k) ≤ Rw) ∧
        (∀ r : Fin m, |a s r - a0 r| ≤ Ra)) →
      vecNormSq (fun i => y i - nnPred (W t) (a t) (x i)) ≤
        Real.exp (-lam0 * t) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) := by
    intro t ht hcl
    let L : ℝ → ℝ := fun s =>
      Real.exp (lam0 * s) * vecNormSq (fun i => y i - nnPred (W s) (a s) (x i))
    have hcont_W : ∀ r k, ContinuousOn (fun s => W s r k) (Set.Icc 0 t) := fun r k s hs =>
      ((hasDerivWithinAt_pi.mp (hode.2.2 s hs.1 r).1) k).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hcont_a : ∀ r, ContinuousOn (fun s => a s r) (Set.Icc 0 t) := fun r s hs =>
      (hode.2.2 s hs.1 r).2.continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hcont_u : ∀ i, ContinuousOn (fun s => nnPred (W s) (a s) (x i)) (Set.Icc 0 t) := fun i => by
      unfold nnPred vecDot
      exact continuousOn_const.mul (contOn_sum Finset.univ fun r _ =>
        (hcont_a r).mul (continuous_max.comp_continuousOn
          ((contOn_sum Finset.univ fun k _ => (hcont_W r k).mul continuousOn_const).prodMk continuousOn_const)))
    have hcont_L : ContinuousOn L (Set.Icc 0 t) := by
      unfold L vecNormSq
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (contOn_sum Finset.univ fun i _ => (continuousOn_const.sub (hcont_u i)).pow 2)
    have hderiv_L : ∀ s ∈ Set.Ico 0 t, ∃ d0 : ℝ, d0 ≤ 0 ∧ HasDerivWithinAt L d0 (Set.Ici s) s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc 0 t := ⟨hs.1, le_of_lt hs.2⟩
      have hrelu_g : ∀ r i, ∃ g : ℝ, (g = 0 ∨ g = 1) ∧
          (vecDot (W s r) (x i) ≠ 0 → g = reluInd (vecDot (W s r) (x i))) ∧
          HasDerivWithinAt (fun τ => relu (vecDot (W τ r) (x i)))
            (g * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)) (Set.Ici s) s := fun r i =>
        hasDerivWithinAt_relu_comp (f := fun τ => vecDot (W τ r) (x i)) (by
          unfold vecDot
          exact hd_sum Finset.univ fun k _ =>
            (((hasDerivWithinAt_pi.mp (hode.2.2 s hs.1 r).1) k).mono (Set.Ici_subset_Ici.mpr hs.1)).mul_const (x i k))
      choose g hg01 hgne hgd using hrelu_g
      have hu_d : ∀ i : Fin n, HasDerivWithinAt (fun τ => nnPred (W τ) (a τ) (x i))
          (∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) *
            ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
              ∑ r : Fin m, (a s r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j)) +
              (m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j))))
          (Set.Ici s) s := by
        intro i
        have hraw := (hd_sum Finset.univ fun r _ =>
          ((hode.2.2 s hs.1 r).2.mono (Set.Ici_subset_Ici.mpr hs.1)).mul (hgd r i)).const_mul
          (Real.sqrt (m : ℝ))⁻¹
        refine hraw.congr_deriv ?_
        have hsq_m : (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
        have hp1 : (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
            a s r * (g r i * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)) =
            ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) *
              ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r : Fin m, (a s r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j))) := by
          calc _ = (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, ∑ j : Fin n,
                  (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) *
                    ((a s r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j))) * vecDot (x i) (x j)) := by
                congr 1; apply Finset.sum_congr rfl; intro r _
                have hinner : vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) =
                    ∑ j : Fin n, (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) * a s r *
                      reluInd (vecDot (W s r) (x j)) * vecDot (x i) (x j)) := by
                  change ∑ k : Fin d, -gradW x y (a s) (W s) r k * x i k = _
                  unfold gradW
                  simp_rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro j _
                  change _ = (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) * a s r *
                    reluInd (vecDot (W s r) (x j)) * ∑ k : Fin d, x i k * x j k)
                  rw [Finset.mul_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro k _; ring
                rw [hinner, Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _; ring
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
                simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
                rw [← mul_assoc, hsq_m]; ring
        have hp2 : (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
            (-gradA x y (W s) (a s) r) * relu (vecDot (W s r) (x i)) =
            ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) *
              ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j))) := by
          unfold gradA
          simp_rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          rw [← hsq_m]; ring
        rw [show (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m,
            ((-gradA x y (W s) (a s) r) * relu (vecDot (W s r) (x i)) +
              a s r * (g r i * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i))) =
            (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, (-gradA x y (W s) (a s) r) * relu (vecDot (W s r) (x i)) +
            (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a s r * (g r i * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)) by
              rw [Finset.sum_add_distrib, mul_add], hp1, hp2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      have hv_d : HasDerivWithinAt (fun τ => vecNormSq (fun i => y i - nnPred (W τ) (a τ) (x i)))
          (-2 * (∑ i : Fin n, ∑ j : Fin n, (y i - nnPred (W s) (a s) (x i)) * (y j - nnPred (W s) (a s) (x j)) *
              ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
                ∑ r : Fin m, (a s r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j))) +
            ∑ i : Fin n, ∑ j : Fin n, (y i - nnPred (W s) (a s) (x i)) * (y j - nnPred (W s) (a s) (x j)) *
              ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j)))))
          (Set.Ici s) s := by
        unfold vecNormSq
        have hraw := hd_sum Finset.univ fun i _ =>
          ((hasDerivWithinAt_const s (Set.Ici s) (y i)).sub (hu_d i)).pow 2
        refine hraw.congr_deriv ?_
        apply Eq.trans (b := ∑ i : Fin n,
            ((-2) * ∑ j : Fin n, (y i - nnPred (W s) (a s) (x i)) * (y j - nnPred (W s) (a s) (x j)) *
                ((m : ℝ)⁻¹ * vecDot (x i) (x j) *
                  ∑ r : Fin m, (a s r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j))) +
            (-2) * ∑ j : Fin n, (y i - nnPred (W s) (a s) (x i)) * (y j - nnPred (W s) (a s) (x j)) *
                ((m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j)))))
        · apply Finset.sum_congr rfl; intro i _
          let ri : ℝ := y i - nnPred (W s) (a s) (x i)
          let Hterm : Fin n → ℝ := fun j => (m : ℝ)⁻¹ * vecDot (x i) (x j) *
            ∑ r : Fin m, (a s r) ^ 2 * g r i * reluInd (vecDot (W s r) (x j))
          let Gterm : Fin n → ℝ := fun j => (m : ℝ)⁻¹ * ∑ r : Fin m, relu (vecDot (W s r) (x i)) * relu (vecDot (W s r) (x j))
          change (2 : ℝ) * ri ^ (2 - 1) * (0 - ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) * (Hterm j + Gterm j)) =
            (-2) * ∑ j : Fin n, ri * (y j - nnPred (W s) (a s) (x j)) * Hterm j +
            (-2) * ∑ j : Fin n, ri * (y j - nnPred (W s) (a s) (x j)) * Gterm j
          have hpow : ri ^ (2 - 1) = ri := by simp
          rw [hpow, zero_sub, mul_neg,
            show -(2 * ri * ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) * (Hterm j + Gterm j)) =
              (-2) * (ri * ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) * (Hterm j + Gterm j)) by ring,
            Finset.mul_sum]
          have hsplit : ∑ j : Fin n, ri * ((y j - nnPred (W s) (a s) (x j)) * (Hterm j + Gterm j)) =
              ∑ j : Fin n, ri * (y j - nnPred (W s) (a s) (x j)) * Hterm j +
              ∑ j : Fin n, ri * (y j - nnPred (W s) (a s) (x j)) * Gterm j := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
          rw [hsplit, mul_add]
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      have hexp_d : HasDerivWithinAt (fun τ => Real.exp (lam0 * τ))
          (lam0 * Real.exp (lam0 * s)) (Set.Ici s) s := by
        have h1 : HasDerivWithinAt (fun τ => lam0 * τ) lam0 (Set.Ici s) s :=
          ((hasDerivWithinAt_id s (Set.Ici s)).const_mul lam0).congr_deriv (by ring)
        exact h1.exp.congr_deriv (by ring)
      refine ⟨_, ?_, hexp_d.mul hv_d⟩
      have hqH := hsubgrad_ok (W s) (a s) (hcl s hsIcc).1 (hcl s hsIcc).2 g
        (fun r i => ⟨hg01 r i, hgne r i⟩) (fun i => y i - nnPred (W s) (a s) (x i))
      have hqG := gramG_quad_nonneg hm x (W s) (fun i => y i - nnPred (W s) (a s) (x i))
      nlinarith [Real.exp_pos (lam0 * s)]
    have hle := antitoneOn_of_right_deriv_nonpos hcont_L hderiv_L t ⟨ht, le_rfl⟩
    simp only [L, mul_zero, Real.exp_zero, one_mul, hode.1, hode.2.1] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-lam0 * t)))
    calc _ = Real.exp (-lam0 * t) * (Real.exp (lam0 * t) * vecNormSq (fun i => y i - nnPred (W t) (a t) (x i))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := hmul
  have hall_close : ∀ s : ℝ, 0 ≤ s →
      (∀ r : Fin m, vecNorm (fun k => W s r k - W0 r k) ≤ Rw) ∧
      (∀ r : Fin m, |a s r - a0 r| ≤ Ra) := by
    let Bad : Set ℝ := { s : ℝ | 0 ≤ s ∧
      ((∃ r : Fin m, Rw ≤ vecNorm (fun k => W s r k - W0 r k)) ∨
        (∃ r : Fin m, Ra ≤ |a s r - a0 r|)) }
    by_contra hnot; push_neg at hnot
    obtain ⟨sb, hsb_nn, hsb⟩ := hnot
    have hBad_ne : Bad.Nonempty := ⟨sb, hsb_nn, by
      by_cases h1 : ∀ r : Fin m, vecNorm (fun k => W sb r k - W0 r k) ≤ Rw
      · obtain ⟨r, hr⟩ := hsb h1; right; exact ⟨r, le_of_lt hr⟩
      · push_neg at h1; obtain ⟨r, hr⟩ := h1; left; exact ⟨r, le_of_lt hr⟩⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun s hs => hs.1⟩
    have hcont_W : ∀ r : Fin m, ContinuousOn (fun s => vecNorm (fun k => W s r k - W0 r k)) (Set.Ici 0) :=
      fun r => Real.continuous_sqrt.comp_continuousOn (contOn_sum Finset.univ fun k _ =>
        (ContinuousOn.sub (fun s hs => ((hasDerivWithinAt_pi.mp (hode.2.2 s hs r).1) k).continuousWithinAt) continuousOn_const).pow 2)
    have hcont_a : ∀ r : Fin m, ContinuousOn (fun s => |a s r - a0 r|) (Set.Ici 0) :=
      fun r => (ContinuousOn.sub (fun s hs => (hode.2.2 s hs r).2.continuousWithinAt) continuousOn_const).abs
    have hBad_closed : IsClosed Bad := by
      have : Bad = (⋃ r : Fin m, { s : ℝ | 0 ≤ s ∧ Rw ≤ vecNorm (fun k => W s r k - W0 r k) }) ∪
          (⋃ r : Fin m, { s : ℝ | 0 ≤ s ∧ Ra ≤ |a s r - a0 r| }) := by
        ext s; simp [Bad, and_or_left]
      rw [this]
      exact (isClosed_iUnion_of_finite fun r =>
          (hcont_W r).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).union
        (isClosed_iUnion_of_finite fun r =>
          (hcont_a r).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
    let t0 : ℝ := sInf Bad
    have ht0_mem : t0 ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have ht0_nn : 0 ≤ t0 := ht0_mem.1
    have hle_t0 : ∀ s ∈ Set.Icc 0 t0,
        (∀ r : Fin m, vecNorm (fun k => W s r k - W0 r k) ≤ Rw) ∧
        (∀ r : Fin m, |a s r - a0 r| ≤ Ra) := by
      intro s hs
      have hsub_lim : ∀ (f : ℝ → ℝ) (rad : ℝ), ContinuousOn f (Set.Ici 0) → f 0 < rad →
          (∀ τ, 0 ≤ τ → τ < t0 → f τ < rad) → ∀ τ ∈ Set.Icc 0 t0, f τ ≤ rad := by
        intro f rad hf hf0 hlt τ hτ
        by_cases hτt : τ = t0
        · subst hτt
          by_cases ht00 : t0 = 0
          · rw [ht00]; exact le_of_lt hf0
          · have ht0p : 0 < t0 := lt_of_le_of_ne ht0_nn (Ne.symm ht00)
            have htend : Filter.Tendsto (fun k : ℕ => max 0 (t0 - 1 / ((k : ℝ) + 1)))
                Filter.atTop (nhdsWithin t0 (Set.Ici 0)) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
                (Filter.Eventually.of_forall fun k => Set.mem_Ici.mpr (le_max_left 0 (t0 - 1 / ((k : ℝ) + 1))))
              have h1 := (tendsto_const_nhds (x := t0)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              have hm := (tendsto_const_nhds (x := (0 : ℝ))).max h1
              simpa [max_eq_right (le_of_lt ht0p)] using hm
            exact le_of_tendsto ((hf.continuousWithinAt ht0_nn).tendsto.comp htend)
              (Filter.Eventually.of_forall fun k => le_of_lt (hlt _ (le_max_left _ _)
                (max_lt ht0p (by
                  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                  linarith))))
        · exact le_of_lt (hlt τ hτ.1 (lt_of_le_of_ne hτ.2 hτt))
      exact ⟨fun r => hsub_lim _ Rw (hcont_W r) (by simp [hode.1, vecNorm, vecNormSq]; positivity)
          (fun τ hτ0 hτt => by by_contra hge; push_neg at hge; linarith [csInf_le hBad_bdd ⟨hτ0, Or.inl ⟨r, hge⟩⟩]) s hs,
        fun r => hsub_lim _ Ra (hcont_a r) (by simp [hode.2.1]; positivity)
          (fun τ hτ0 hτt => by by_contra hge; push_neg at hge; linarith [csInf_le hBad_bdd ⟨hτ0, Or.inr ⟨r, hge⟩⟩]) s hs⟩
    have hloss_s : ∀ s ∈ Set.Icc 0 t0, vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) ≤
        Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) := fun s hs => by
      have hl := hloss_of_close s hs.1 fun τ hτ => hle_t0 τ ⟨hτ.1, hτ.2.trans hs.2⟩
      have := Real.sqrt_le_sqrt hl
      rw [Real.sqrt_mul (le_of_lt (Real.exp_pos _)),
        show Real.exp (-lam0 * s) = (Real.exp (-(lam0 / 2) * s)) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring,
        Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at this
      exact this
    have hdrift_W : ∀ r : Fin m, vecNorm (fun k => W t0 r k - W0 r k) ≤ RwP := fun r => by
      have hbd := vecNorm_sub_le_of_deriv_exp_clean (d := d) (f := fun s => W s r)
        (f' := fun s k => -gradW x y (a s) (W s) r k)
        (A := 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ))
        (lam := lam0 / 2) ht0_nn (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _)) (Real.sqrt_nonneg _)) (by linarith [hlam])
        (fun s hs => (hode.2.2 s hs.1 r).1)
        (fun s hs => by
          have hneg : vecNorm (fun k => -gradW x y (a s) (W s) r k) = vecNorm (gradW x y (a s) (W s) r) := by
            unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro k _; ring
          rw [hneg]
          have ha_abs : |a s r| ≤ 2 := by
            have h0 : |a0 r| = 1 := by rcases ha0 r with h | h <;> simp [h]
            have hRa1 : Ra ≤ 1 := by unfold Ra; rw [div_le_one (by positivity)]; nlinarith
            have htri : |a s r| ≤ |a s r - a0 r| + |a0 r| := by simpa using abs_add_le (a s r - a0 r) (a0 r)
            linarith [(hle_t0 s hs).2 r]
          have hg := gradW_vecNorm_le hm x y (a s) (W s) r hx
          calc _ ≤ 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) / Real.sqrt (m : ℝ) :=
                hg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ha_abs (Real.sqrt_nonneg _)) (vecNorm_nonneg _)) (Real.sqrt_nonneg _))
            _ ≤ _ := by
                have := mul_le_mul_of_nonneg_left (hloss_s s hs) (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ))
                exact (div_le_div_of_nonneg_right this (Real.sqrt_nonneg _)).trans_eq (by ring))
      rw [hode.1] at hbd; exact hbd.trans_eq (by simp only [RwP]; field_simp; ring)
    have hdrift_a : ∀ r : Fin m, |a t0 r - a0 r| ≤ RaP := fun r => by
      have hbd := abs_sub_le_of_deriv_exp (f := fun s => a s r)
        (f' := fun s => -gradA x y (W s) (a s) r)
        (A := 4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) *
          Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) / Real.sqrt (m : ℝ))
        (lam := lam0 / 2) ht0_nn (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by linarith [hlam])
        (fun s hs => (hode.2.2 s hs.1 r).2)
        (fun s hs => by
          rw [abs_neg]; unfold gradA
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          have hsum : |∑ i : Fin n, (nnPred (W s) (a s) (x i) - y i) * relu (vecDot (W s r) (x i))| ≤
              4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) *
                Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) := by
            calc _ ≤ ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| * |vecDot (W s r) (x i)| := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                  rw [abs_mul, abs_sub_comm]
                  exact mul_le_mul_of_nonneg_left (by
                    have hr := relu_le_abs (vecDot (W s r) (x i)); rw [abs_of_nonneg hr.1]; exact hr.2) (abs_nonneg _)
              _ ≤ ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| *
                    (4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ))) := by
                  apply Finset.sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  have hdiff : |vecDot (W s r) (x i) - vecDot (W0 r) (x i)| ≤ Rw := by
                    rw [← vecDot_sub_left]
                    calc _ ≤ vecNorm (fun k => W s r k - W0 r k) * vecNorm (x i) := abs_vecDot_le _ _
                      _ = vecNorm (fun k => W s r k - W0 r k) := by rw [vecNorm_eq_one_of_sq (hx i), mul_one]
                      _ ≤ Rw := (hle_t0 s hs).1 r
                  have htri : |vecDot (W s r) (x i)| ≤
                      |vecDot (W s r) (x i) - vecDot (W0 r) (x i)| + |vecDot (W0 r) (x i)| := by
                    simpa using abs_add_le (vecDot (W s r) (x i) - vecDot (W0 r) (x i)) (vecDot (W0 r) (x i))
                  have hb := hbound i r; simp only [thr] at hb; linarith
              _ = 4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) * ∑ i : Fin n, |y i - nnPred (W s) (a s) (x i)| := by
                  rw [← Finset.sum_mul, mul_comm]
              _ ≤ 4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) *
                    (Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) :=
                  mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_vecNorm _) (by positivity)
              _ = _ := by ring
          calc _ ≤ (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) *
                  Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ ≤ _ := by
                have := mul_le_mul_of_nonneg_left (hloss_s s hs)
                  (by positivity : 0 ≤ (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) *
                    Real.sqrt (n : ℝ)))
                linarith [show (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) *
                    Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i))) =
                  (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) * Real.sqrt (n : ℝ)) *
                    vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) by ring,
                  show (Real.sqrt (m : ℝ))⁻¹ * (4 * Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) * Real.sqrt (n : ℝ)) *
                    (Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - nnPred W0 a0 (x i))) =
                  4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) *
                    Real.sqrt (Real.log (4 * (m : ℝ) * (n : ℝ) / δ)) / Real.sqrt (m : ℝ) *
                    Real.exp (-(lam0 / 2) * s) by ring])
      rw [hode.2.1] at hbd; exact hbd.trans_eq (by simp only [RaP]; field_simp; ring)
    rcases ht0_mem.2 with ⟨r0, hr0⟩ | ⟨r0, hr0⟩
    · linarith [hdrift_W r0]
    · linarith [hdrift_a r0]
  intro t ht
  have hfinal := hloss_of_close t ht (fun s hs => hall_close s hs.1)
  have hsw1 : vecNormSq (fun i => nnPred (W t) (a t) (x i) - y i) =
      vecNormSq (fun i => y i - nnPred (W t) (a t) (x i)) := by
    unfold vecNormSq; apply Finset.sum_congr rfl; intro i _; ring
  have hsw0 : vecNormSq (fun i => nnPred W0 a0 (x i) - y i) =
      vecNormSq (fun i => y i - nnPred W0 a0 (x i)) := by
    unfold vecNormSq; apply Finset.sum_congr rfl; intro i _; ring
  rwa [hsw1, hsw0]

end Audit.A8147
