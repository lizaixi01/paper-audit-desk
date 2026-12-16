import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s4

open Classical in
noncomputable def indepSets {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter (fun I => G.IsIndepSet (I : Set V))

noncomputable def indepPoly {V : Type} [Fintype V] (lam : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ I ∈ indepSets G, lam ^ I.card

def indepFrom {V : Type} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

open Classical in
noncomputable def jPairs {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V × Finset V) :=
  ((Finset.univ : Finset V).powerset ×ˢ (Finset.univ : Finset V).powerset).filter
    (fun p => indepFrom G p.1 p.2 ∧ (G.induce ((p.1 : Set V) ∪ (p.2 : Set V))).IsBipartite)

open Classical in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (lam : ℝ), 0 ≤ lam →
    let e1 := indepPoly lam G.bipartiteDoubleCover
    let e2 := ∑ I ∈ indepSets G.bipartiteDoubleCover, lam ^ I.card
    let e3 :=
      ∑ p ∈ ((Finset.univ : Finset V).powerset ×ˢ (Finset.univ : Finset V).powerset).filter
        (fun p => indepFrom G p.1 p.2), lam ^ (p.1.card + p.2.card)
    let e4 := ∑ p ∈ jPairs G, lam ^ (p.1.card + p.2.card)
    let e5 := ∑ p ∈ (indepSets G ×ˢ indepSets G), lam ^ (p.1.card + p.2.card)
    let e6 := (indepPoly lam G) ^ 2
    e1 = e2 ∧ e2 = e3 ∧ e3 ≥ e4 ∧ e4 = e5 ∧ e5 = e6

end Audit.A3613s4
