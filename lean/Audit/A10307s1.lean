import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10307s1

def IsIntegerValuedPolynomial (p : ℤ → ℤ) : Prop :=
  ∃ Q : Polynomial ℚ, ∀ n : ℤ, (p n : ℚ) = Q.eval (n : ℚ)

def claim_1 : Prop :=
  ∀ (ell k m : ℕ) (χ : (Fin ell → ℤ) → Fin m) (p : Fin k → ℤ → ℤ),
    (∀ i : Fin k, IsIntegerValuedPolynomial (p i)) →
    (∀ i : Fin k, p i 0 = 0) →
    ∀ v : Fin k → (Fin ell → ℤ),
      ∃ (n : ℤ) (u : Fin ell → ℤ) (c : Fin m),
        ∀ i : Fin k, χ (u + (p i n) • v i) = c

end Audit.A10307s1
