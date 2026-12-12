import Mathlib

set_option autoImplicit false

namespace Audit.A1849s2

def binomInt (m : ℤ) (r : ℕ) : ℤ := (Nat.choose m.toNat r : ℤ)

def claim_1 : Prop := ∀ k n : ℤ, 2 ≤ k → 5 * k - 1 < n →
  binomInt (k - 1) 2 + (n - k + 1) * (k - 1) + (n - k + 1) / 2 - ((n - 5) + 4 * (k - 1) + 2) =
  binomInt (k - 2) 2 + (n - 5 - (k - 1) + 1) * (k - 2) + (n - 5 - 3 * (k - 1) + 1) / 2

end Audit.A1849s2
