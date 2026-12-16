import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4421s3

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    let main := Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n
    main ≤ n.factorial ∧ (n.factorial : ℝ) ≤ Real.exp (1 / (12 * (n : ℝ))) * main

end Audit.A4421s3
