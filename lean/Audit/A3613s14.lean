import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s14

noncomputable def indepSetsFinset {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun I : Finset V => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b)

noncomputable def indepPoly {V : Type} [Fintype V] (lam : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ I ∈ indepSetsFinset G, lam ^ I.card

def copiesGraph {V : Type} (t : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin t × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact G.ne_of_adj h.2 rfl

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (lam : ℝ), 0 ≤ lam → ∀ t : ℕ,
    indepPoly lam (copiesGraph t G) = (indepPoly lam G) ^ t

end Audit.A3613s14
