import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s5

def claim_1 : Prop :=
  ∀ N m k : ℕ,
    (if (k : ℤ) ≥ (N : ℤ) - m then 0
     else if 2 * (k : ℤ) ≥ N ∧ (k : ℤ) < (N : ℤ) - m then
       2 * ((N : ℤ) - m - k)
     else (N : ℤ) - 2 * m) =
      (if (k : ℤ) ≥ (N : ℤ) - m then 0
       else if 2 * (k : ℤ) ≥ N ∧ (k : ℤ) < (N : ℤ) - m then
         2 * ((N : ℤ) - m - k)
       else (N : ℤ) - 2 * m)

end Audit.A3489s5
