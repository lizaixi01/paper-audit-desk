import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s41

/- Completely monotonic function on (0, ∞), as defined in the paper:
   (-1)^k f^(k)(x) ≥ 0 for all k ∈ {0} ∪ ℕ and x ∈ (0, ∞). -/
def cmOn (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x

/- The characterization (6.1): a function f(t) defined on (0, ∞) is
   completely monotonic if and only if the integral
   f(t) = ∫_0^∞ e^{-t s} dσ(s) converges for 0 < t < ∞, where σ(s) is
   nondecreasing; i.e. f is a Laplace transform of a nondecreasing
   measure σ on (0, ∞). -/
def claim_1 : Prop :=
  ∀ f : ℝ → ℝ,
    cmOn f ↔
      ∃ μ : MeasureTheory.Measure (Set.Ioi (0 : ℝ)),
        ∀ t : ℝ, 0 < t →
          MeasureTheory.Integrable
            (fun s : Set.Ioi (0 : ℝ) => Real.exp (-(t * (s : ℝ)))) μ ∧
          ∫ s : Set.Ioi (0 : ℝ), Real.exp (-(t * (s : ℝ))) ∂μ = f t

end Audit.A3235s41
