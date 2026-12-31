import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10885s15

noncomputable def euclideanNorm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖v i‖ ^ 2)

noncomputable def matrixOpNorm {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : n → ℂ,
    euclideanNorm x ≤ 1 ∧ r = euclideanNorm (Matrix.mulVec A x)}

def IndependentFamily {Ω : Type} [MeasurableSpace Ω]
    {ι : Type} [Fintype ι] (P : MeasureTheory.Measure Ω)
    (X : ι → Ω → ℝ) : Prop :=
  ∀ (S : ι → Set ℝ), (∀ i, MeasurableSet (S i)) →
    P {ω | ∀ i, X i ω ∈ S i} = ∏ i, P {ω | X i ω ∈ S i}

def IsStandardNormal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧
    MeasureTheory.Measure.map X P = ProbabilityTheory.gaussianReal 0 1

def IsRademacher {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧
    P {ω | X ω = 1} = (1 : ENNReal) / 2 ∧
    P {ω | X ω = -1} = (1 : ENNReal) / 2 ∧
    P {ω | ¬(X ω = 1 ∨ X ω = -1)} = 0

noncomputable def randomSeries {d1 d2 n : ℕ} {Ω : Type}
    (B : Fin n → Matrix (Fin d1) (Fin d2) ℂ)
    (ξ : Fin n → Ω → ℝ) (ω : Ω) : Matrix (Fin d1) (Fin d2) ℂ :=
  ∑ k, ((ξ k ω : ℂ) • B k)

noncomputable def rectangularVariance {d1 d2 n : ℕ}
    (B : Fin n → Matrix (Fin d1) (Fin d2) ℂ) : ℝ :=
  max
    (matrixOpNorm (∑ k, B k * Matrix.conjTranspose (B k)))
    (matrixOpNorm (∑ k, Matrix.conjTranspose (B k) * B k))

noncomputable def tailBound (d1 d2 : ℕ) (sigmaSq t : ℝ) : ℝ :=
  ((d1 + d2 : ℕ) : ℝ) * Real.exp (-(t ^ 2 / (2 * sigmaSq)))

def gaussianRectangularClaim : Prop :=
  ∀ (d1 d2 n : ℕ), 0 < d1 → 0 < d2 →
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P],
  ∀ (B : Fin n → Matrix (Fin d1) (Fin d2) ℂ) (ξ : Fin n → Ω → ℝ),
    IndependentFamily P ξ →
    (∀ k, IsStandardNormal P (ξ k)) →
    ∀ t : ℝ, 0 ≤ t →
      ENNReal.toReal (P {ω | t ≤ matrixOpNorm (randomSeries B ξ ω)}) ≤
        tailBound d1 d2 (rectangularVariance B) t

def rademacherRectangularClaim : Prop :=
  ∀ (d1 d2 n : ℕ), 0 < d1 → 0 < d2 →
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P],
  ∀ (B : Fin n → Matrix (Fin d1) (Fin d2) ℂ) (ξ : Fin n → Ω → ℝ),
    IndependentFamily P ξ →
    (∀ k, IsRademacher P (ξ k)) →
    ∀ t : ℝ, 0 ≤ t →
      ENNReal.toReal (P {ω | t ≤ matrixOpNorm (randomSeries B ξ ω)}) ≤
        tailBound d1 d2 (rectangularVariance B) t

def claim_1 : Prop :=
  gaussianRectangularClaim ∧ rademacherRectangularClaim

end Audit.A10885s15
