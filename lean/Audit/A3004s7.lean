import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s7

def laurentResidue (A N : ℕ) (P : Polynomial ℚ) : ℚ :=
  ∑ k ∈ Finset.range (N + A + 2),
    P.coeff k * (Nat.choose (2 * A + N + 1 - k) (N + A + 1 - k) : ℚ)

def claim_1 : Prop :=
  ∀ (A N : ℕ) (P : Polynomial ℚ),
    laurentResidue A N P =
      laurentResidue A N (P.comp (1 - Polynomial.X))

end Audit.A3004s7
