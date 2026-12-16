import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s8

def v (n : Nat) : Nat :=
  (n.factorization).sum fun p α => p + if α = 1 then 0 else α

def L (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log 10 n + 1

def claim_1 : Prop :=
  ∀ n : Nat, 1 ≤ n → v n ≤ n ∧ L (v n) ≤ L n

end Audit.A3538s8
