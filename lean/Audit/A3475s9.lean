import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s9

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (m : ℕ) (hm : 1 ≤ m)
    (K : Type) (_ : Field K) (_ : Fintype K) (hcard : Fintype.card K = p ^ (2 * m)),
    let q := p ^ m
    ∀ (a0 a1 : K), a1 ≠ a0 ^ q →
      ∀ (c : K), c ^ q = c → c ≠ 1 →
        ∀ (a b : K),
          Set.ncard {x : K |
            (x + a) ^ (q + 1) + a0 * (x + a) ^ q + a1 * (x + a)
              - c * (x ^ (q + 1) + a0 * x ^ q + a1 * x) = b} ≤ 2

end Audit.A3475s9
