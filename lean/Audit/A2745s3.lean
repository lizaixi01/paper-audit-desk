import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2745s3

def collinear (p q x : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (x.2 - p.2) - (x.1 - p.1) * (q.2 - p.2) = 0

def line_through (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | collinear p q x}

def is_determined_line (P : Set (ℝ × ℝ)) (L : Set (ℝ × ℝ)) : Prop :=
  ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ L = line_through p q

def incident_lines (P : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Set (Set (ℝ × ℝ)) :=
  {L | is_determined_line P L ∧ p ∈ L}

def non_collinear (P : Set (ℝ × ℝ)) : Prop :=
  ¬ ∃ L : Set (ℝ × ℝ), (∃ p q : ℝ × ℝ, p ∈ L ∧ q ∈ L ∧ p ≠ q) ∧ ∀ x ∈ P, x ∈ L

def claim_1 : Prop :=
  ∀ (n : ℕ) (P : Set (ℝ × ℝ)),
    Set.Finite P →
    Set.ncard P = n →
    non_collinear P →
    ∃ p ∈ P, Set.ncard (incident_lines P p) ≥ ⌈(n : ℚ) / 26⌉ + 2

end Audit.A2745s3
