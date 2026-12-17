import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s26

def binom (a k : Nat) : Int :=
  (a.choose k : Int)

def residue (k p : Nat) : Nat :=
  k % p

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (a k p : Nat),
    p.Prime ∧ 0 < a ∧ 0 < k →
    (∑ j ∈ Finset.range (k + 1),
        -((-1 : Int) ^ (j / p)) * binom a (j / p) : Int) =
      -((p : Int)) * ((-1 : Int) ^ (k / p)) * binom (a - 1) (k / p) +
        (((p - 1 : Int) - (residue k p : Int)) *
          ((-1 : Int) ^ (k / p)) * binom a (k / p))

end Audit.A4030s26
