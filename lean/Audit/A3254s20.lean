import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s20

def setMul {F : Type*} [Mul F] (A B : Set F) : Set F :=
  {z | ∃ a ∈ A, ∃ b ∈ B, z = a * b}

def setAdd {F : Type*} [Add F] (A B : Set F) : Set F :=
  {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b}

def claim_1 : Prop :=
  ∃ c₁ c₂ : ℝ, c₁ > 0 ∧ c₂ > 0 ∧
    ∀ (F : Type*) [Field F] (A B C : Set F),
      A.Finite → B.Finite → C.Finite →
      A ≠ {0} → B ≠ {0} → C ≠ {0} →
      (ringChar F ≠ 0 →
        ((A.ncard : ℝ) * (B.ncard : ℝ) * (C.ncard : ℝ)) ≤
          c₁ * (ringChar F : ℝ) ^ 2) →
      ((setAdd A (setMul B C)).ncard : ℝ) ≥
        c₂ * Real.sqrt ((A.ncard : ℝ) * (B.ncard : ℝ) * (C.ncard : ℝ)) ∧
      ((setMul A (setAdd B C)).ncard : ℝ) ≥
        c₂ * Real.sqrt ((A.ncard : ℝ) * (B.ncard : ℝ) * (C.ncard : ℝ))

end Audit.A3254s20
