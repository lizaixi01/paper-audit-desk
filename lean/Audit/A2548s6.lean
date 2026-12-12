import Mathlib

set_option autoImplicit false

namespace Audit.A2548s6

def eulerQuotient (m u : ℕ) : ℕ :=
  if Nat.Coprime m u then ((u ^ Nat.totient m - 1) / m) % m else 0

def claim_1 : Prop :=
  ∀ p u : ℕ, Nat.Prime p → 3 < p → Odd p → Nat.Coprime u (2 * p) →
    (fun t : ℕ => eulerQuotient (2 * p) (u + 2 * t * p)) '' Set.Iio p =
      (fun l : ℕ => 2 * l) '' Set.Iio p

end Audit.A2548s6
