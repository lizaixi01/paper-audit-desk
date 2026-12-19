import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5225s11

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n k : Nat, n ≥ 1 → k < n → ∀ ℓ ∈ Finset.range 3,
    (Nat.choose (9 * n) (9 * k + 3 * ℓ) : Int) % 3 =
      (Nat.choose (3 * n) (3 * k + ℓ) : Int) % 3

end Audit.A5225s11
