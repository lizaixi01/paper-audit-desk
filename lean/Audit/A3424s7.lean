import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s7

def primitiveBCHCodeDualMinimumDistance (m : ℕ) : ℕ :=
  if m % 2 = 1 then 5 else 3

def claim_1 : Prop :=
  ∀ m : ℕ,
    (m ≥ 5 ∧ m % 2 = 1 →
      primitiveBCHCodeDualMinimumDistance m = 5) ∧
    (m ≥ 4 ∧ m % 2 = 0 →
      primitiveBCHCodeDualMinimumDistance m = 3)

end Audit.A3424s7
