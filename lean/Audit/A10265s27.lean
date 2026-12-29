import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s27

noncomputable def field15Rhs (n : ℕ) (s u : ℝ) : ℝ :=
  ((n : ℝ) - 1) * Real.rpow u (2 - 2 / ((n : ℝ) - 1)) * (s - u)

noncomputable def field16Rhs (n : ℕ) (s u : ℝ) : ℝ :=
  (n : ℝ) * (u * u) * (s - u)

noncomputable def field15 (τ : ℝ) (n : ℕ) (s u : ℝ) : ℝ :=
  field15Rhs n s u / τ

noncomputable def field16 (τ : ℝ) (n : ℕ) (s u : ℝ) : ℝ :=
  field16Rhs n s u / τ

def claim_1 : Prop :=
  ∀ (τ s u : ℝ), 0 < τ → 0 ≤ s → 0 < u →
    Filter.Tendsto
      (fun n : ℕ => (field15 τ n s u - field16 τ n s u) / (n : ℝ))
      Filter.atTop
      (nhds (0 : ℝ))

end Audit.A10265s27
