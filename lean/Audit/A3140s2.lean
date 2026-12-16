import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s2

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact (Nat.Prime p)],
    Odd p →
    0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
      Module.finrank (ZMod p) F = m →
      ∀ (Q : QuadraticForm (ZMod p) F),
        (∀ y : F, (∀ x : F, Q (x + y) - Q x - Q y = 0) → y = 0) →
        ∀ lam : F,
          ‖∑ x : F,
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^
              (Q x - Algebra.trace (ZMod p) F (lam * x)).val‖ =
            (p : ℝ) ^ ((m : ℝ) / 2)

end Audit.A3140s2
