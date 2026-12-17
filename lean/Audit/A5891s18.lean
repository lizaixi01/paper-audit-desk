import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s18

def claim_1 : Prop :=
  ∀ (c : ℕ → ℕ) (p : ℕ) (a b r t : ℝ), 0 < a →
    (∀ n : ℕ, 1 ≤ n →
      a * (n : ℝ)^r * (p : ℝ)^n ≤ (c n : ℝ) ∧
      (c n : ℝ) ≤ b * (n : ℝ)^t * (p : ℝ)^n) →
    Filter.Tendsto (fun n : ℕ => (c n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds (p : ℝ))

end Audit.A5891s18
