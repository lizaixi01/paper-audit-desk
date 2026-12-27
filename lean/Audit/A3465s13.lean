import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s13

noncomputable def graphDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card {w : Fin n // G.Adj v w}

def minDegreeAtLeast {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) : Prop :=
  ∀ v : Fin n, c * (n : ℝ) ≤ (graphDegree G v : ℝ)

def girthAtMostFour {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∃ a b c : Fin n,
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∨
  (∃ a b c d : Fin n,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (c : ℝ),
    0 < c →
    (n : ℝ) > (c ^ 2)⁻¹ →
    minDegreeAtLeast G c →
    girthAtMostFour G

end Audit.A3465s13
