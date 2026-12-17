import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s38

noncomputable def bookRel (k : ℕ) : (Fin 2 ⊕ Fin k) → (Fin 2 ⊕ Fin k) → Prop :=
  fun v w => (v = Sum.inl 0 ∧ w = Sum.inl 1) ∨ (∃ a b, v = Sum.inl a ∧ w = Sum.inr b)

noncomputable def bookGraph (k : ℕ) : SimpleGraph (Fin 2 ⊕ Fin k) :=
  SimpleGraph.fromRel (bookRel k)

noncomputable def bipartiteRel (p q : ℕ) : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → Prop :=
  fun v w => ∃ a b, v = Sum.inl a ∧ w = Sum.inr b

noncomputable def completeBipartite (p q : ℕ) : SimpleGraph (Fin p ⊕ Fin q) :=
  SimpleGraph.fromRel (bipartiteRel p q)

noncomputable def containsCopy {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)

noncomputable def edgesBetween {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card

set_option maxHeartbeats 100000 in
noncomputable def claim_1 : Prop :=
  ∀ (k l : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V),
    k ≤ l →
    ¬ containsCopy (bookGraph (k + 1)) G →
    ¬ containsCopy (completeBipartite 2 (l + 1)) G →
    let A : Finset V := G.neighborFinset u
    let B : Finset V := Finset.univ \ (G.neighborFinset u ∪ {u})
    let n : ℕ := Fintype.card V
    (∑ v ∈ A, ((G.degree v : ℤ) - (k : ℤ) - 1))
      ≤ ∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ)) = (edgesBetween G A B : ℤ) ∧
    (edgesBetween G A B : ℤ) = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ))
      ≤ ((n : ℤ) - (G.degree u : ℤ) - 1) * (l : ℤ)

end Audit.A4299s38
