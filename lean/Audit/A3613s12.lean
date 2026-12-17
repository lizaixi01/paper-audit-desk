import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s12

open scoped BigOperators

def isIndependent {V : Type} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b

noncomputable def partition {V : Type} [Fintype V] (G : SimpleGraph V) (x : ℝ) : ℝ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (isIndependent G), x ^ s.card

def balancedComplete (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  completeBipartiteGraph (Fin d) (Fin d)

def claim_1 : Prop := by
  classical
  exact ∀ (N d : ℕ) (G : SimpleGraph (Fin N)), 0 < d → G.IsRegularOfDegree d →
    ∀ x : ℝ, 0 ≤ x →
      let b : ℝ := (N : ℝ) / (2 * d)
      partition G x ≤ partition (balancedComplete d) x ^ b ∧
        partition (balancedComplete d) x ^ b = (2 * (1 + x) ^ d - 1) ^ b

end Audit.A3613s12
