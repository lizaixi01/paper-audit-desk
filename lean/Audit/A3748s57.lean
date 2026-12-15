import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s57

def strong_structure_statement (k r d : ℕ) : Prop :=
  r ∣ k ∧ d < r + 3

def claim_1 : Prop :=
  ∀ (k r d : ℕ), strong_structure_statement k r d → r < d + 3

end Audit.A3748s57
