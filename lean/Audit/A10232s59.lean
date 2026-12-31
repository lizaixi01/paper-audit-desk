import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s59

noncomputable def noiseVariance (σ : ℝ) : NNReal :=
  ⟨σ ^ (2 : ℕ), sq_nonneg σ⟩

noncomputable def chiSquareMeasure (n : ℕ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map
    (fun z : Fin n → ℝ => ∑ i : Fin n, z i ^ (2 : ℕ))
    (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 (1 : NNReal)))

noncomputable def gaussianZMeasure (n : ℕ) (σ : ℝ) :
    MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin n =>
      ProbabilityTheory.gaussianReal 0 (noiseVariance σ))

def observedY {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (β : Fin p → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (∑ j : Fin p, X i j * β j) + z i

def energyD {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (β : Fin p → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n,
    (observedY X β z i - ∑ j : Fin p, X i j * β j) ^ (2 : ℕ)

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → 0 < p →
  ∀ (σ : ℝ), 0 < σ →
  ∀ (X : Fin n → Fin p → ℝ),
    (∀ j : Fin p, ∑ i : Fin n, (X i j) ^ (2 : ℕ) = 1) →
  ∀ (β : Fin p → ℝ),
    MeasureTheory.Measure.map
      (energyD X β)
      (gaussianZMeasure n σ)
    =
    MeasureTheory.Measure.map
      (fun t : ℝ => σ ^ (2 : ℕ) * t)
      (chiSquareMeasure n)

end Audit.A10232s59
