import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8996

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

def bracketThree (n m l : ℕ) : ℕ :=
  if n ≤ m - 1 then n.choose 2
  else (m - 1).choose 2 + ((n - (m - 1)) / (l - 1)) * (l - 1).choose 2 +
    ((n - (m - 1)) % (l - 1)).choose 2
def bracketTwo (n m : ℕ) : ℕ :=
  (m / 2 - 1).choose 2 + ((m - 2) / 2) * (n - m / 2 + 1)

noncomputable def exN (n : ℕ) {β : Type} (H : SimpleGraph β) : ℕ := by
  classical
  exact Nat.findGreatest (fun e => ∃ G : SimpleGraph (Fin n), ¬ HasSubgraph G H ∧ Nat.card G.edgeSet = e) (n.choose 2)

def claim_1 : Prop :=
  ∀ k l n, 2 ≤ k → 4 ≤ l → Even l → k * l ≤ n →
    exN n (forestG (List.replicate k l)) = max (bracketThree n (k * l) l) (bracketTwo n (k * l)) ∧
    (∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → IsExtremalFor G (forestG (List.replicate k l)) →
      (∃ (β : Type) (G0 : SimpleGraph β), Nat.card β = n - k * l + 1 ∧
        IsExtremalFor G0 (SimpleGraph.pathGraph (l - 1)) ∧
        GraphIsoExists G (unionG (completeG (k * l - 1)) G0)) ∨
      GraphIsoExists G (joinG (completeG (k * l / 2 - 1)) (emptyG (n - k * l / 2 + 1))))

end Audit.A8996
