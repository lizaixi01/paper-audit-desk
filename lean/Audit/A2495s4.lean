import Mathlib

set_option autoImplicit false

namespace Audit.A2495s4

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s n : ℕ), 0 < s → 0 < n → p.Prime →
    Nat.gcd (p ^ s - 1) n = 1 →
    ∀ t : GaloisField p s, t ≠ 0 →
      ∃ β : GaloisField p s, β ≠ 0 ∧ t = β ^ n

end Audit.A2495s4
