import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s32

noncomputable def charFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Ω → E) (t : E) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ t (X ω) : ℝ) : ℂ)) ∂μ

noncomputable def jointCharFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Ω → E) (Y : Ω → F) (t : E) (s : F) : ℂ :=
  ∫ ω, Complex.exp
    (Complex.I * (((inner ℝ t (X ω) + inner ℝ s (Y ω)) : ℝ) : ℂ)) ∂μ

noncomputable def empChar {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (X : Fin n → Ω → E) (t : E) (ω : Ω) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k : Fin n,
    Complex.exp (Complex.I * ((inner ℝ t (X k ω) : ℝ) : ℂ))

noncomputable def empJointChar {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) (X : Fin n → Ω → E) (Y : Fin n → Ω → F)
    (t : E) (s : F) (ω : Ω) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k : Fin n,
    Complex.exp
      (Complex.I * (((inner ℝ t (X k ω) + inner ℝ s (Y k ω)) : ℝ) : ℂ))

noncomputable def empXi {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) (X : Fin n → Ω → E) (Y : Fin n → Ω → F)
    (t : E) (s : F) (ω : Ω) : ℂ :=
  empJointChar n X Y t s ω - empChar n X t ω * empChar n Y s ω

noncomputable def empZeta {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) (X : Fin n → Ω → E) (Y : Fin n → Ω → F)
    (t : E) (s : F) (ω : Ω) : ℂ :=
  ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * empXi n X Y t s ω

noncomputable def charCovR {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Ω → E) (Y : Ω → F)
    (t t' : E) (s s' : F) : ℂ :=
  (charFun μ X (t - t') - charFun μ X t * star (charFun μ X t')) *
  (charFun μ Y (s - s') - charFun μ Y s * star (charFun μ Y s'))

noncomputable def claim_1 : Prop :=
  ∀ (p q n : ℕ), 0 < p → 0 < q → 0 < n →
  ∀ (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure μ →
  ∀ (X : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Ω → EuclideanSpace ℝ (Fin q))
    (Xs : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (Ys : Fin n → Ω → EuclideanSpace ℝ (Fin q)),
    Measurable X →
    Measurable Y →
    (∀ k : Fin n, Measurable (Xs k)) →
    (∀ k : Fin n, Measurable (Ys k)) →
    ProbabilityTheory.IndepFun X Y μ →
    ProbabilityTheory.iIndepFun (fun k ω => (Xs k ω, Ys k ω)) μ →
    (∀ k : Fin n, MeasureTheory.Measure.map (Xs k) μ =
      MeasureTheory.Measure.map X μ) →
    (∀ k : Fin n, MeasureTheory.Measure.map (Ys k) μ =
      MeasureTheory.Measure.map Y μ) →
    (∀ k : Fin n, MeasureTheory.Measure.map
      (fun ω => (Xs k ω, Ys k ω)) μ =
      MeasureTheory.Measure.map (fun ω => (X ω, Y ω)) μ) →
    MeasureTheory.Integrable (fun ω => ‖X ω‖) μ →
    MeasureTheory.Integrable (fun ω => ‖Y ω‖) μ →
    ∀ (t t' : EuclideanSpace ℝ (Fin p))
      (s s' : EuclideanSpace ℝ (Fin q)),
      (∫ ω, empZeta n Xs Ys t s ω ∂μ) = 0 ∧
      (∫ ω, empZeta n Xs Ys t s ω *
        star (empZeta n Xs Ys t' s' ω) ∂μ) =
        ((((n : ℂ) - 1) / (n : ℂ)) *
          charCovR μ X Y t t' s s') ∧
      (∫ ω, Complex.normSq (empZeta n Xs Ys t s ω) ∂μ) =
        ((((n : ℝ) - 1) / (n : ℝ)) *
          ((1 - Complex.normSq (charFun μ X t)) *
            (1 - Complex.normSq (charFun μ Y s)))) ∧
      (∫ ω, Complex.normSq (empZeta n Xs Ys t s ω) ∂μ) ≤ 1

end Audit.A10234s32
