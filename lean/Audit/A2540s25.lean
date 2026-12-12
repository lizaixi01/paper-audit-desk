import Mathlib

set_option autoImplicit false

namespace Audit.A2540s25

def ClassicalZeroFreeRegion (β : ℝ) : Set ℂ :=
  {s : ℂ | 1 - β / Real.log (|s.im| + 2) ≤ s.re ∧ s.re ≤ 10}

def claim_1 : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 ∧
    ∀ β : ℝ, 0 < β → β < β₀ →
      (∀ s ∈ ClassicalZeroFreeRegion β, s ≠ 1 → riemannZeta s ≠ 0) ∧
      (∀ s ∈ ClassicalZeroFreeRegion β, s ≠ 1 → DifferentiableAt ℂ riemannZeta s) ∧
      (∃ c : ℂ, c ≠ 0 ∧
        Filter.Tendsto (fun s : ℂ => (s - 1) * riemannZeta s)
          (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) (nhds c)) ∧
      (∃ C : ℝ, ∀ s ∈ ClassicalZeroFreeRegion β, s ≠ 1 →
        ‖riemannZeta s - (s - 1)⁻¹‖ ≤ C * Real.log (|s.im| + 2)) ∧
      (∃ C : ℝ, ∀ s ∈ ClassicalZeroFreeRegion β, s ≠ 1 →
        ‖(riemannZeta s)⁻¹‖ ≤ C * Real.log (|s.im| + 2))

end Audit.A2540s25
