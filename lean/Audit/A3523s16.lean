import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3523s16

open scoped BigOperators

def claim_1 : Prop :=
  ∀ K m : ℕ, ∃ C t : ℕ, ∀ n : ℕ, 1 ≤ n → m*(n+K)^K ≤ C*n^t

end Audit.A3523s16
