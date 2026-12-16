import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s1

def isSquare (K : Type) [Field K] [Fintype K] (a : K) : Prop :=
  a ≠ 0 ∧ a ^ ((Nat.card K - 1) / 2) = 1

def isNonsquare (K : Type) [Field K] [Fintype K] (a : K) : Prop :=
  a ≠ 0 ∧ a ^ ((Nat.card K - 1) / 2) = -1

def claim_1 : Prop :=
  ∀ (p q m : ℕ) (K : Type) [Field K] [Fintype K],
    Nat.Prime p →
    3 < p →
    0 < m →
    q = p ^ m →
    Nat.card K = q →
    (q % 3 = 2 → isNonsquare K (-3 : K)) ∧
    (q % 3 ≠ 2 → isSquare K (-3 : K))

end Audit.A3394s1
