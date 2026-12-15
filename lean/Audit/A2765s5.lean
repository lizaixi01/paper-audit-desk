import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s5

universe u

def hamPath {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ l : List V,
    l.Nodup ∧
    l.length = Fintype.card V ∧
    (∀ v : V, v ∈ l) ∧
    l.IsChain G.Adj

def hamCycle {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ l : List V,
    l.Nodup ∧
    l.length = Fintype.card V ∧
    (∀ v : V, v ∈ l) ∧
    l.IsChain G.Adj ∧
    ∃ h : l ≠ [], G.Adj (l.getLast h) (l.head h)

def completePlusIsolated (n : ℕ) : SimpleGraph (Fin (n - 1) ⊕ Unit) :=
  SimpleGraph.fromRel (fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => a ≠ b
    | _, _ => False)

def completePlusPendant (n : ℕ) : SimpleGraph (Fin (n - 1) ⊕ Bool) :=
  SimpleGraph.fromRel (fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inl a, Sum.inr b => b = true ∧ (a : ℕ) = 0
    | Sum.inr b, Sum.inl a => b = true ∧ (a : ℕ) = 0
    | Sum.inr _, Sum.inr _ => False)

def claim_1 : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ),
    Fintype.card V = n →
    (G.edgeFinset.card ≥ Nat.choose (n - 1) 2 →
      ¬ Nonempty (G ≃g completePlusIsolated n) → hamPath G) ∧
    (G.edgeFinset.card > Nat.choose (n - 1) 2 →
      ¬ Nonempty (G ≃g completePlusPendant n) → hamCycle G)

end Audit.A2765s5
