import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s4

noncomputable def indepSets {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun I => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b)

noncomputable def indepPoly {V : Type} [Fintype V] [DecidableEq V] (lam : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ I ∈ indepSets G, lam ^ I.card

def doubleCover {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) where
  Adj x y := x.2 ≠ y.2 ∧ G.Adj x.1 y.1
  symm := ⟨fun x y h => ⟨Ne.symm h.1, G.symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl _ h.2⟩

def indepFrom {V : Type} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def bipInduced {V : Type} (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∃ c : V → Fin 2, ∀ a ∈ W, ∀ b ∈ W, G.Adj a b → c a ≠ c b

noncomputable def indepFromPairs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V × Finset V) := by
  classical
  exact Finset.univ.filter (fun p => indepFrom G p.1 p.2)

noncomputable def jSets {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V × Finset V) := by
  classical
  exact Finset.univ.filter (fun p => indepFrom G p.1 p.2 ∧ bipInduced G (p.1 ∪ p.2))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ), 0 ≤ lam →
    indepPoly lam (doubleCover G) = ∑ I ∈ indepSets (doubleCover G), lam ^ I.card ∧
    (∑ I ∈ indepSets (doubleCover G), lam ^ I.card) =
      ∑ p ∈ indepFromPairs G, lam ^ (p.1.card + p.2.card) ∧
    (∑ p ∈ indepFromPairs G, lam ^ (p.1.card + p.2.card)) ≥
      ∑ p ∈ jSets G, lam ^ (p.1.card + p.2.card) ∧
    (∑ p ∈ jSets G, lam ^ (p.1.card + p.2.card)) =
      ∑ A ∈ indepSets G, ∑ B ∈ indepSets G, lam ^ (A.card + B.card) ∧
    (∑ A ∈ indepSets G, ∑ B ∈ indepSets G, lam ^ (A.card + B.card)) =
      indepPoly lam G ^ 2

end Audit.A3613s4
