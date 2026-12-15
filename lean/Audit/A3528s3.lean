import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s3

/-- The parameter δ for a distance-regular 2-fold cover of K_n with parameter c,
    where δ = n - rc - 2 and r = 2. -/
def delta_param (n c : ℤ) : ℤ := n - 2 * c - 2

/-- 
Proposition 5.4 (pairsofcovers).
Suppose X is a distance-regular 2-fold cover of K_n with parameter c.
Then the distance-2 graph X₂ is a distance-regular 2-fold cover of K_n with parameter
n - 2 - c, and δ(X₂) = -δ(X).
-/
def claim_1 : Prop :=
  ∀ (n c : ℕ), c ≤ n - 2 →
  delta_param (n : ℤ) ((n : ℤ) - 2 - (c : ℤ)) = -(delta_param (n : ℤ) (c : ℤ))

end Audit.A3528s3
