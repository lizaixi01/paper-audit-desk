import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2925s6

inductive RBColor where
  | red : RBColor
  | blue : RBColor

def ell3CongruentCopy (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ p u : EuclideanSpace ℝ (Fin n),
    ‖u‖ = 1 ∧ s = {p, p + u, p + (2 : ℝ) • u}

def claim_1 : Prop :=
  ∀ (n : ℕ) (c : EuclideanSpace ℝ (Fin n) → RBColor),
    (∃ s : Set (EuclideanSpace ℝ (Fin n)),
      ell3CongruentCopy n s ∧ ∀ x ∈ s, c x = RBColor.red) ∨
    (∀ a b : EuclideanSpace ℝ (Fin n), a ≠ b →
      ∃ p : EuclideanSpace ℝ (Fin n),
        c (p + a) = RBColor.blue ∧ c (p + b) = RBColor.blue)

end Audit.A2925s6
