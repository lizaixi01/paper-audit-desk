import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s20

noncomputable def logSum (x ω : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if x / ω < (n : ℝ) then (n : ℝ)⁻¹ else 0

def claim_1 : Prop :=
  ∃ c : ℝ → ℝ, (∀ A : ℝ, 0 ≤ c A) ∧ Filter.Tendsto c Filter.atTop (nhds 0) ∧
    ∀ A x ω : ℝ, 1 ≤ A → A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
      |logSum x ω - Real.log ω| ≤ c A * Real.log ω

end Audit.A3478s20
