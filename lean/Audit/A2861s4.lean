import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s4

def claim_1 : Prop :=
  ∀ (ell : ℕ) (r : ℕ) (c : ℕ → Fin r), Function.Surjective c →
    ∃ (a d : ℕ), ∀ j : ℕ, j < ell → c (a + j * d) = c a

end Audit.A2861s4
