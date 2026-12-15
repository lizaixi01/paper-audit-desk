import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s3

open MeasureTheory ProbabilityTheory

noncomputable def bernoulliProbMeasure (p : ℝ) : Measure Bool :=
  (ENNReal.ofReal p) • Measure.dirac true + (ENNReal.ofReal (1 - p)) • Measure.dirac false

noncomputable def bernoulliSetMeasure (N : ℕ) (τ : ℝ) : Measure (Finset (Fin N)) :=
  (Measure.pi (fun _ : Fin N => bernoulliProbMeasure τ)).map
    (fun x : Fin N → Bool => Finset.univ.filter (fun k : Fin N => x k = true))

noncomputable def dft (N : ℕ) (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ t : Fin N, f t * Complex.exp
    (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))

noncomputable def totalVariation (N : ℕ) [NeZero N] (g : Fin N → ℂ) : ℝ :=
  ∑ t : Fin N, ‖g t - g (t - 1)‖

def isTVMinimizer (N : ℕ) [NeZero N] (Ω : Finset (Fin N)) (f g : Fin N → ℂ) : Prop :=
  (∀ k ∈ Ω, dft N g k = dft N f k) ∧
  ∀ h : Fin N → ℂ, (∀ k ∈ Ω, dft N h k = dft N f k) →
    totalVariation N g ≤ totalVariation N h

def claim_1 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) [NeZero N], ∀ τ : ℝ, 0 < τ → τ < 1 →
      ∀ f : Fin N → ℂ,
        ((Finset.univ.filter (fun t : Fin N => f t ≠ f (t - 1))).card : ℝ)
            ≤ α * (Real.log (N : ℝ))⁻¹ * (τ * (N : ℝ)) →
        ∑ t : Fin N, f t = dft N f 0 →
        1 - C * (N : ℝ) ^ (-M) ≤
          (bernoulliSetMeasure N τ).real
            {Ω : Finset (Fin N) | isTVMinimizer N Ω f f ∧
              ∀ g : Fin N → ℂ, isTVMinimizer N Ω f g → g = f}

end Audit.A3832s3
