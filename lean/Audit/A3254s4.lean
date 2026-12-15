import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s4

def claim_1 : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (F : Type) [Field F] [DecidableEq F] (A B C : Finset F),
      A ≠ {0} → B ≠ {0} → C ≠ {0} →
      (ringChar F ≠ 0 →
        ((A.card * B.card * C.card : ℝ) ≤ c₁ * (ringChar F : ℝ) ^ 2)) →
      c₂ * Real.sqrt (A.card * B.card * C.card : ℝ)
        ≤ ((Finset.image₂ (· + ·) A (Finset.image₂ (· * ·) B C)).card : ℝ) ∧
      c₂ * Real.sqrt (A.card * B.card * C.card : ℝ)
        ≤ ((Finset.image₂ (· * ·) A (Finset.image₂ (· + ·) B C)).card : ℝ)

end Audit.A3254s4
