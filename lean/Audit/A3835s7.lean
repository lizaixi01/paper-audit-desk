import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s7

open Classical in
noncomputable def adjEntry {V : Type*} [Fintype V] (G : SimpleGraph V) (i j : V) : ℝ :=
  if G.Adj i j then 1 else 0

noncomputable def adjacencyEigenvalues {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  {x | ∃ v : V → ℝ, v ≠ 0 ∧ ∀ i : V, ∑ j : V, adjEntry G i j * v j = x * v i}

noncomputable def spectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (adjacencyEigenvalues G)

def isCliqueFree {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) : Prop :=
  ¬ ∃ s : Finset V, s.card = q ∧ G.IsClique (↑s : Set V)

noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (r : ℕ),
    isCliqueFree G (r + 1) →
      spectralRadius G ≤ (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ)

end Audit.A3835s7
