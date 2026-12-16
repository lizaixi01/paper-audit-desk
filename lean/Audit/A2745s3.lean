import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2745s3

def IsLine (L : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ L = {p : ℝ × ℝ | a * p.1 + b * p.2 = c}

def determinedLines (P : Finset (ℝ × ℝ)) : Set (Set (ℝ × ℝ)) :=
  {L | IsLine L ∧ 2 ≤ ((↑P : Set (ℝ × ℝ)) ∩ L).ncard}

def NonCollinear (P : Finset (ℝ × ℝ)) : Prop :=
  ¬ ∃ L : Set (ℝ × ℝ), IsLine L ∧ ∀ p ∈ P, p ∈ L

noncomputable def incidentLineNumber (P : Finset (ℝ × ℝ)) (p : ℝ × ℝ) : ℕ :=
  {L ∈ determinedLines P | p ∈ L}.ncard

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ P : Finset (ℝ × ℝ), P.card = n → NonCollinear P →
    ∃ p ∈ P, (n : ℝ) / 26 + 2 ≤ (incidentLineNumber P p : ℝ)

end Audit.A2745s3
