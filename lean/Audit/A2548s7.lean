import Mathlib

set_option autoImplicit false

namespace Audit.A2548s7

def eulerQuotient (m u : Nat) : Nat :=
  if Nat.gcd m u = 1 then ((u ^ Nat.totient m - 1) / m) % m else 0

def binarySeq (p u : Nat) : Nat :=
  if ((eulerQuotient (2 * p) u : ℚ) / (2 * p : ℚ) < 1 / 2) then 0 else 1

def wtA (p i : Nat) : Nat :=
  (Finset.filter (fun t => binarySeq p (i + 2 * t * p) ≠ 0) (Finset.range p)).card

def claim_1 : Prop :=
  ∀ (p i : Nat), Nat.Prime p → 3 < p → Odd p → 0 ≤ i → i < 2 * p →
    wtA p i = if Nat.gcd i (2 * p) = 1 then (p - 1) / 2 else 0

end Audit.A2548s7
