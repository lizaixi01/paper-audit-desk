import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10307s2

def ratSize (x : ℚ) : ℕ :=
  max (Int.natAbs x.num) x.den

def IsIntegerValuedPolynomial (p : ℤ → ℤ) : Prop :=
  ∃ P : Polynomial ℚ, ∀ z : ℤ, P.eval (z : ℚ) = (p z : ℚ)

def combinationPoint {ell k : ℕ}
    (u : Fin ell → ℚ)
    (v : Fin k → Fin ell → ℚ)
    (p : Fin k → ℤ → ℤ)
    (n : ℤ)
    (c : Fin k → ℚ) : Fin ell → ℚ :=
  u + ∑ i, (c i * (p i n : ℚ)) • v i

def claim_1 : Prop :=
  ∀ (ell m : ℕ) (χ : (Fin ell → ℚ) → Fin m)
    (M : ℕ) (k : ℕ) (p : Fin k → ℤ → ℤ),
      (∀ i, IsIntegerValuedPolynomial (p i)) →
      (∀ i, p i 0 = 0) →
      ∀ (v : Fin k → Fin ell → ℚ),
        ∃ (n : ℤ) (u : Fin ell → ℚ),
          ∀ (c d : Fin k → ℚ),
            (∀ i, ratSize (c i) ≤ M) →
            (∀ i, ratSize (d i) ≤ M) →
              χ (combinationPoint u v p n c) =
                χ (combinationPoint u v p n d)

end Audit.A10307s2
