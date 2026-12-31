import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11358

open MeasureTheory

def hkmBounded {M : Type*} [MeasurableSpace M] (k : M → M → ℝ) : Prop :=
  Measurable (fun z : M × M => k z.1 z.2) ∧
    ∃ C : ℝ, ∀ x y, |k x y| ≤ C

def hkmPD {M : Type*} (k : M → M → ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (x : Fin n → M),
    0 ≤ ∑ i, ∑ j, a i * a j * k (x i) (x j)

noncomputable def hkmEnergy {M : Type*} [MeasurableSpace M]
    (k : M → M → ℝ) (s : SignedMeasure M) : ℝ :=
  ∫ᵛ y, (∫ᵛ x, k x y ∂<•s) ∂<•s

def hkmStrict {M : Type*} [MeasurableSpace M] (k : M → M → ℝ) : Prop :=
  hkmBounded k ∧ ∀ s : SignedMeasure M, s ≠ 0 → 0 < hkmEnergy k s

noncomputable def hkmGamma {M : Type*} [MeasurableSpace M] (k : M → M → ℝ)
    (P Q : ProbabilityMeasure M) : ℝ :=
  Real.sqrt (hkmEnergy k ((P : Measure M).toSignedMeasure - (Q : Measure M).toSignedMeasure))

def hkmCharacteristic {M : Type*} [MeasurableSpace M] (k : M → M → ℝ) : Prop :=
  hkmBounded k ∧ hkmPD k ∧
    ∀ P Q : ProbabilityMeasure M, hkmGamma k P Q = 0 ↔ P = Q

def claim_1 : Prop :=
  ∀ (M : Type*) [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (k : M → M → ℝ), hkmStrict k → hkmCharacteristic k

noncomputable def hkmAtomic {M : Type*} [MeasurableSpace M]
    {n : ℕ} (a : Fin n → ℝ) (x : Fin n → M) : SignedMeasure M :=
  ∑ i, a i • (Measure.dirac (x i)).toSignedMeasure

theorem hkmAtomic_eval {M : Type*} [MeasurableSpace M] {n : ℕ}
    (a : Fin n → ℝ) (x : Fin n → M) (f : M → ℝ) (hf : Measurable f) :
    (∫ᵛ y, f y ∂<•(hkmAtomic a x)) = ∑ i, a i * f (x i) := by
  have hi (i : Fin n) : (Measure.dirac (x i)).toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact integrable_dirac' hf.stronglyMeasurable (by simp)
  unfold hkmAtomic
  rw [VectorMeasure.integral_finsetSum_vectorMeasure
    (s := Finset.univ) (μ := fun i => a i • (Measure.dirac (x i)).toSignedMeasure)
    (fun i _ => (hi i).smul_vectorMeasure (a i))]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    integral_dirac' f (x i) hf.stronglyMeasurable, smul_eq_mul]

theorem hkmAtomic_energy {M : Type*} [MeasurableSpace M] {n : ℕ}
    {k : M → M → ℝ} (h : hkmBounded k) (a : Fin n → ℝ) (x : Fin n → M) :
    hkmEnergy k (hkmAtomic a x) = ∑ i, ∑ j, a i * a j * k (x i) (x j) := by
  have eval (y : M) : (∫ᵛ u, k u y ∂<•(hkmAtomic a x)) = ∑ i, a i * k (x i) y :=
    hkmAtomic_eval a x (fun u => k u y)
      (h.1.comp (measurable_id.prodMk measurable_const))
  have hm : Measurable (fun y => ∑ i, a i * k (x i) y) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (h.1.comp (measurable_const.prodMk measurable_id))
  unfold hkmEnergy
  simp_rw [eval]
  rw [hkmAtomic_eval a x _ hm, Finset.sum_comm (f := fun i j => a i * a j * k (x i) (x j))]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← mul_assoc, mul_comm (a j) (a i)]

theorem hkmEnergy_zero {M : Type*} [MeasurableSpace M] (k : M → M → ℝ) :
    hkmEnergy k 0 = 0 :=
  VectorMeasure.integral_zero_vectorMeasure

theorem hkmGram {M : Type*} [MeasurableSpace M] {k : M → M → ℝ}
    (h : hkmStrict k) : hkmPD k := by
  intro n a x
  rw [← hkmAtomic_energy h.1 a x]
  by_cases he : hkmAtomic a x = 0
  · rw [he, hkmEnergy_zero]
  exact (h.2 _ he).le

theorem prove_claim_1 : claim_1 := by
  intro M _ _ _ k h
  refine ⟨h.1, hkmGram h, ?_⟩
  intro P Q
  constructor
  · intro hz
    by_contra hne
    have hs : (P : Measure M).toSignedMeasure - (Q : Measure M).toSignedMeasure ≠ 0 := by
      intro he
      exact hne (ProbabilityMeasure.toMeasure_injective
        (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (sub_eq_zero.mp he)))
    exact (Real.sqrt_pos.mpr (h.2 _ hs)).ne' hz
  · rintro rfl
    unfold hkmGamma
    rw [sub_self, hkmEnergy_zero, Real.sqrt_zero]

end Audit.A11358
