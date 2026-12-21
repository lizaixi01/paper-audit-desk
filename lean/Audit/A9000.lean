import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9000

def HasSubgraph {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ f : β → α, Function.Injective f ∧ ∀ a b : β, H.Adj a b → G.Adj (f a) (f b)

def GraphIsoExists {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ e : α ≃ β, ∀ a b : α, G.Adj a b ↔ H.Adj (e a) (e b)

def unionG {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | _, _ => False

def joinG {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | _, _ => True

def completeG (k : ℕ) : SimpleGraph (Fin k) := ⊤
def emptyG (k : ℕ) : SimpleGraph (Fin k) := ⊥

def forestVertex (ks : List ℕ) := Σ i : Fin ks.length, Fin (ks.get i)
def forestRel (ks : List ℕ) (a b : forestVertex ks) : Prop :=
  a.1 = b.1 ∧ a.2.val + 1 = b.2.val
def forestG (ks : List ℕ) : SimpleGraph (forestVertex ks) := SimpleGraph.fromRel (forestRel ks)

def IsExtremalFor {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ¬ HasSubgraph G H ∧
    ∀ (γ : Type) (G' : SimpleGraph γ), Nat.card γ = Nat.card α → ¬ HasSubgraph G' H →
      Nat.card G'.edgeSet ≤ Nat.card G.edgeSet

noncomputable def exN (n : ℕ) {β : Type} (H : SimpleGraph β) : ℕ := by
  classical
  exact Nat.findGreatest (fun e => ∃ G : SimpleGraph (Fin n), ¬ HasSubgraph G H ∧ Nat.card G.edgeSet = e) (n.choose 2)

def claim_1 : Prop :=
  (∀ n k, exN n (forestG [6 * k, 6 * k, 4 * k]) = exN n (forestG [8 * k, 4 * k, 4 * k])) ∧
  (∀ n k, 14 * k ≤ n →
    ∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → IsExtremalFor G (forestG [6 * k, 6 * k, 4 * k]) →
      ((∃ (β : Type) (G0 : SimpleGraph β), Nat.card β + 16 * k = n + 1 ∧
          IsExtremalFor G0 (forestG [4 * k]) ∧
          GraphIsoExists G (unionG (completeG (16 * k - 1)) G0)) ∨
        GraphIsoExists G (joinG (completeG (8 * k - 1)) (emptyG (n - 8 * k + 1)))))

end Audit.A9000
