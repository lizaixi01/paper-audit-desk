import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s15

def claim_1 : Prop :=
  ∀ (k l s m n : ℕ), l ≤ k → 0 < s → 0 < n →
    Nat.choose ((k+l)*s*m+n) n ≤ (n+(k+l)*s)^((k+l)*s*m)

end Audit.A5891s15
