import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s8

def claim_1 : Prop :=
  ∀ N : ℕ, 0 < N → ∃ q : ℕ, Nat.Prime q ∧ N < q ∧ q ≤ 2 * N

end Audit.A2686s8
