import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2739s8

open MeasureTheory

def inLrho2 {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) (ρ : Ω → NNReal) (f : Ω → K) : Prop :=
  AEStronglyMeasurable f μ ∧ Integrable (fun s => (ρ s : ℝ) * ‖f s‖ ^ 2) μ

noncomputable def weightedSqNorm {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) (ρ : Ω → NNReal) (f : Ω → K) : ℝ :=
  integral μ (fun s => (ρ s : ℝ) * ‖f s‖ ^ 2)

noncomputable def weightedInner {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) (ρ : Ω → NNReal) (f g : Ω → K) : K :=
  integral μ (fun s => (ρ s : ℝ) • (f s * star (g s)))

def firstCondition {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) (ρ : Ω → NNReal) (A a : K) (f g : Ω → K) : Prop :=
  0 ≤ integral μ (fun s =>
    (ρ s : ℝ) * RCLike.re ((A * g s - f s) * (star (f s) - star a * star (g s))))

def secondCondition {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) (ρ : Ω → NNReal) (A a : K) (f g : Ω → K) : Prop :=
  weightedSqNorm μ ρ (fun s => f s - ((a + A) / 2) * g s) ≤
    (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * weightedSqNorm μ ρ g

def weightedInequality {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) (ρ : Ω → NNReal) (A a : K) (f g : Ω → K) : Prop :=
  (0 ≤ weightedSqNorm μ ρ f * weightedSqNorm μ ρ g -
        ‖weightedInner μ ρ f g‖ ^ 2) ∧
    (weightedSqNorm μ ρ f * weightedSqNorm μ ρ g -
        ‖weightedInner μ ρ f g‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * (weightedSqNorm μ ρ g) ^ 2)

def claim_1 : Prop :=
  ∀ {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) (ρ : Ω → NNReal),
    Measurable ρ →
    ∀ (A a : K) (f g : Ω → K),
      inLrho2 μ ρ f →
      inLrho2 μ ρ g →
      ((firstCondition μ ρ A a f g ↔ secondCondition μ ρ A a f g) ∧
        ((firstCondition μ ρ A a f g → weightedInequality μ ρ A a f g) ∧
          (secondCondition μ ρ A a f g → weightedInequality μ ρ A a f g)))

end Audit.A2739s8
