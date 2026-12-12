import Mathlib

set_option autoImplicit false

namespace Audit.A2495s3

def cyclotomicCoset (m e : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ m - 1)).image fun s => (e * 3 ^ s) % (3 ^ m - 1)

def claim_1 : Prop :=
  ∀ m e : ℕ, 0 < m → e ≤ 3 ^ m - 2 → Nat.gcd e (3 ^ m - 1) = 2 →
    (cyclotomicCoset m e).card = m

end Audit.A2495s3
