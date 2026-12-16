import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s5

noncomputable def invGammaDensity (θ x : ℝ) : ℝ :=
  if 0 < x then (Real.Gamma θ)⁻¹ * x ^ (-θ - 1) * Real.exp (-(1 / x)) else 0

noncomputable def invGammaMeasure (θ : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (invGammaDensity θ x))

noncomputable def IndepFamily {Ω ι : Type*} [MeasurableSpace Ω] (F : ι → Ω → ℝ) (P : MeasureTheory.Measure Ω) (μ : ι → MeasureTheory.Measure ℝ) : Prop :=
  ∀ (s : Finset ι) (t : ι → Set ℝ), (∀ i, MeasurableSet (t i)) →
    P {ω | ∀ i ∈ s, F i ω ∈ t i} = ∏ i ∈ s, μ i (t i)

noncomputable def zetaRec {Ω : Type*} (l : ℕ) (η b : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => b 0
  | (n + 1) => fun ω => if n + 1 ≤ l then b (n + 1) ω else b (n + 1) ω * (1 + zetaRec l η b n ω / η (n + 1) ω)

noncomputable def etaPrime {Ω : Type*} (l : ℕ) (η b : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  b k ω * (1 + η k ω / zetaRec l η b (k - 1) ω)

noncomputable def bPrime {Ω : Type*} (l : ℕ) (η b : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ((zetaRec l η b (k - 1) ω)⁻¹ + (η k ω)⁻¹)⁻¹

noncomputable def origFamily {Ω : Type*} (l N : ℕ) (η b : ℕ → Ω → ℝ) :
    ({k : ℕ // l < k ∧ k ≤ N} ⊕ {k : ℕ // l ≤ k ∧ k ≤ N}) → Ω → ℝ :=
  fun s => match s with
    | Sum.inl k => η k.val
    | Sum.inr k => b k.val

noncomputable def origMeasure (l N : ℕ) (α β : ℕ → ℝ) :
    ({k : ℕ // l < k ∧ k ≤ N} ⊕ {k : ℕ // l ≤ k ∧ k ≤ N}) → MeasureTheory.Measure ℝ :=
  fun s => match s with
    | Sum.inl k => invGammaMeasure (α k.val)
    | Sum.inr k => invGammaMeasure (β k.val)

noncomputable def transFamily {Ω : Type*} (l N : ℕ) (η b : ℕ → Ω → ℝ) :
    ({k : ℕ // l < k ∧ k ≤ N} ⊕ ({k : ℕ // l < k ∧ k ≤ N} ⊕ Unit)) → Ω → ℝ :=
  fun s => match s with
    | Sum.inl k => etaPrime l η b k.val
    | Sum.inr (Sum.inl k) => bPrime l η b k.val
    | Sum.inr (Sum.inr _) => zetaRec l η b N

noncomputable def transMeasure (l N : ℕ) (α β : ℕ → ℝ) :
    ({k : ℕ // l < k ∧ k ≤ N} ⊕ ({k : ℕ // l < k ∧ k ≤ N} ⊕ Unit)) → MeasureTheory.Measure ℝ :=
  fun s => match s with
    | Sum.inl k => invGammaMeasure (α k.val)
    | Sum.inr (Sum.inl k) => invGammaMeasure (β k.val)
    | Sum.inr (Sum.inr _) => invGammaMeasure (β l)

noncomputable def claim_1 : Prop :=
  ∀ (N l : ℕ), 1 ≤ l → l < N →
  ∀ (α β : ℕ → ℝ),
  (∀ k, l < k → k ≤ N → 0 < α k) →
  (∀ k, l ≤ k → k ≤ N → 0 < β k) →
  (∀ k, l < k → k ≤ N → β k = β l + α k) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (η b : ℕ → Ω → ℝ),
  (∀ k, Measurable (η k)) →
  (∀ k, Measurable (b k)) →
  IndepFamily (origFamily l N η b) P (origMeasure l N α β) →
  IndepFamily (transFamily l N η b) P (transMeasure l N α β)

end Audit.A3546s5
