import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3244s33

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (q : ℕ),
    (∑ k ∈ Finset.range ((3 * (2 * q + 1)) / 3 + 1),
      (Nat.choose (3 * (2 * q + 1)) (3 * k + 1) : ℤ) * -((-1 : ℤ) ^ k)) =
      (-3 : ℤ) * (-27 : ℤ) ^ q ∧
    (∑ k ∈ Finset.range ((3 * (2 * (q + 1))) / 3 + 1),
      (Nat.choose (3 * (2 * (q + 1))) (3 * k + 1) : ℤ) * -((-1 : ℤ) ^ k)) =
      (-9 : ℤ) * (-27 : ℤ) ^ q

end Audit.A3244s33
