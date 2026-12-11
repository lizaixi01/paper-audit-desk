import Mathlib

set_option autoImplicit false

namespace Audit.A1725s1

noncomputable def auxFun (p q : ℕ) (x : ℝ) : ℝ :=
  (x - 1) / 2 + Real.sqrt (2 * (q : ℝ) - (p : ℝ) * x + (1 + x) ^ 2 / 4)

def claim_1 : Prop :=
  ∀ p q : ℕ, 2 * q ≤ p * (p - 1) →
    AntitoneOn (auxFun p q) (Set.Icc 0 ((p : ℝ) - 1))

end Audit.A1725s1
