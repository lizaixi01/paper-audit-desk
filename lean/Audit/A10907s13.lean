import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s13

noncomputable def envelope (μ L x : ℝ) : ℝ :=
  L / ((L - μ * x) * Real.sqrt (1 + (4 * μ * L / (1 - μ^2)) * x))

def claim_1 : Prop :=
  ∀ μ L : ℝ, 0 ≤ μ → μ < 1 → Real.sqrt ((1 - μ^2) / 2) < L →
    let f := envelope μ L
    (∀ x ∈ Set.Icc 0 L, 0 < f x) ∧
    (∃ c ∈ Set.Ioc 0 L, AntitoneOn f (Set.Icc 0 c) ∧ MonotoneOn f (Set.Icc c L)) ∧
    (∀ x ∈ Set.Icc 0 L, f x ≤ max (f 0) (f L)) ∧
    f 0 = 1 ∧
    f L = 1 / ((1 - μ) * Real.sqrt (1 + 4 * μ * L^2 / (1 - μ^2))) ∧
    HasDerivWithinAt f (-μ / (1 - μ^2) * (2 * L - (1 - μ^2) / L)) (Set.Icc 0 L) 0

end Audit.A10907s13
