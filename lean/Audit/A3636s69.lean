import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s69

noncomputable def signedPathEigenvalue (n j : ℕ) : ℝ :=
  2 * Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1))

def claim_1 : Prop :=
  signedPathEigenvalue 2 1 = 1 ∧ signedPathEigenvalue 2 2 = -1

end Audit.A3636s69
