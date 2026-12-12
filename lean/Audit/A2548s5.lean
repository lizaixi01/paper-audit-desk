import Mathlib

set_option autoImplicit false

namespace Audit.A2548s5

def eulerQuotient (m : ℕ) (u : ℤ) : ℤ :=
  if 0 ≤ u ∧ (Int.gcd u (m : ℤ) = 1) then ((u ^ Nat.totient m - 1) / (m : ℤ)) % (m : ℤ) else 0

def claim_1 : Prop :=
  ∀ (p : ℕ) (u v t : ℤ), Nat.Prime p → Odd p → 3 < p → 0 ≤ u → 0 ≤ v → 0 ≤ u + 2 * t * (p : ℤ) → Int.gcd (u * v) (2 * (p : ℤ)) = 1 →
    Even (eulerQuotient (2 * p) u) ∧
    ((eulerQuotient (2 * p) (u + 2 * t * (p : ℤ)) : ℤ) : ZMod (2 * p)) = ((eulerQuotient (2 * p) u : ℤ) : ZMod (2 * p)) + (t : ZMod (2 * p)) * ((p : ZMod (2 * p)) - 1) * ((u : ZMod (2 * p))⁻¹) ∧
    Int.ModEq (2 * (p : ℤ)) (eulerQuotient (2 * p) (u * v)) (eulerQuotient (2 * p) u + eulerQuotient (2 * p) v)

end Audit.A2548s5
