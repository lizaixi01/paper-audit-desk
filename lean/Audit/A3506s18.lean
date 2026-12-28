import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s18

noncomputable def pVal (n Delta : ℕ) (delta : ℝ) : ℝ :=
  delta * (Delta : ℝ) * Real.log (n : ℝ) / (n : ℝ)

noncomputable def kVal (n Delta : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / ((Delta - 1 : ℕ) : ℝ))

def claim_1 : Prop :=
  ∀ (n Delta : ℕ) (delta : ℝ),
    3 ≤ Delta →
    Delta ≤ n →
    0 < delta →
    pVal n Delta delta * (kVal n Delta : ℝ) ≥ delta * Real.log (n : ℝ)

end Audit.A3506s18
