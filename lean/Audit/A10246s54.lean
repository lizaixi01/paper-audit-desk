import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s54

structure SingleConstraintCMDP where
  Policy : Type
  constraintReturn : Policy → ℝ
  d : ℝ

def J_C (m : SingleConstraintCMDP) (π : m.Policy) : ℝ :=
  m.constraintReturn π

def positivePart (x : ℝ) : ℝ :=
  max x 0

def claim_1 : Prop :=
  ∀ (m : SingleConstraintCMDP)
    (ν : ℕ → ℝ)
    (α : ℕ → ℝ)
    (π : ℕ → m.Policy)
    (k : ℕ),
      ν (k + 1) =
        positivePart (ν k + α k * (J_C m (π k) - m.d))

end Audit.A10246s54
