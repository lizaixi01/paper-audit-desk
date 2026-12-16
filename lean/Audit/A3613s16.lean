import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s16

def copiesGraph {V : Type} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (Fin t × V) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∧ G.Adj x.2 y.2

def completeBip (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j

noncomputable def indepPoly {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ Finset.univ.filter (fun I : Finset V => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b), lam ^ I.card

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) (N d : ℕ) (lam : ℝ),
    Nat.card V = N →
    (∀ v : V, Nat.card {u // G.Adj v u} = d) →
    (∃ f : V → Bool, ∀ a b : V, G.Adj a b → f a ≠ f b) →
    0 < d →
    2 ∣ N →
    0 ≤ lam →
    indepPoly (copiesGraph G d) lam ≤ indepPoly (copiesGraph (completeBip d) (N / 2)) lam →
    indepPoly G lam ≤ indepPoly (completeBip d) lam ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s16
