import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s43

def IsCompletelyMonotonicOnPos (f : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioi (0 : ℝ))) ∧
    ∀ (k : ℕ) (t : ℝ), 0 < t →
      0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f t

noncomputable def laplaceKernel (t : ℝ) (s : NNReal) : ℝ :=
  Real.exp (-(t * (s : ℝ)))

def IsLaplaceTransformOfNondecreasingMeasure (f : ℝ → ℝ) : Prop :=
  ∃ σ : MeasureTheory.Measure NNReal,
    ∀ t : ℝ, 0 < t →
      MeasureTheory.Integrable (laplaceKernel t) σ ∧
        f t = ∫ s : NNReal, laplaceKernel t s ∂σ

def claim_1 : Prop :=
  ∀ f : ℝ → ℝ,
    IsCompletelyMonotonicOnPos f ↔ IsLaplaceTransformOfNondecreasingMeasure f

end Audit.A3235s43
