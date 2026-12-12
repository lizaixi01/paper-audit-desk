import Mathlib

set_option autoImplicit false

namespace Audit.A1983s3

def claim_1 : Prop :=
  ∀ n l t : ℕ, 0 < n → 0 < l → 7 ≤ l → (l : ℚ) ≤ ((n : ℚ) - 1) / 2 →
    t = Nat.ceil (((n : ℚ) - 2) / ((l : ℚ) - 3)) →
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ (G.edgeSet.ncard : ℤ) =
      (n : ℤ) + (t : ℤ) +
        (Nat.choose t 2 : ℤ) * ((n : ℤ) - 2 -
          (Nat.floor (((n : ℚ) - 2) / ((l : ℚ) - 3)) : ℤ) * ((l : ℤ) - 3)) +
        (Nat.choose (t + Nat.floor (((n : ℚ) - 2) / ((l : ℚ) - 3)) -
          Nat.ceil (((n : ℚ) - 2) / ((l : ℚ) - 3))) 2 : ℤ) *
          ((l : ℤ) + 1 - (n : ℤ) +
            (Nat.floor (((n : ℚ) - 2) / ((l : ℚ) - 3)) : ℤ) * ((l : ℤ) - 3))

end Audit.A1983s3
