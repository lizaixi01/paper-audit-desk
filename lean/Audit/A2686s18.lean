import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s18

def claim_1 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    let r : ℝ := 1024 * (q : ℝ) * Real.log (q : ℝ)
    let t : ℝ := (2 : ℝ) ^ (30 : ℕ) * (q : ℝ) * Real.log (q : ℝ) ^ (2 : ℕ)
    (q : ℝ) ^ (4 * r) ≤ Real.exp (t / 2) ∧ Real.exp (t / 2) ≤ (2 : ℝ) ^ t

end Audit.A2686s18
