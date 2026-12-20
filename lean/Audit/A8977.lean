import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8977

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

def bracketThree (n m l : ℕ) : ℕ :=
  if n ≤ m - 1 then n.choose 2
  else (m - 1).choose 2 + ((n - (m - 1)) / (l - 1)) * (l - 1).choose 2 +
    ((n - (m - 1)) % (l - 1)).choose 2

noncomputable def exConN (n : ℕ) {β : Type} (H : SimpleGraph β) : ℕ := by
  classical
  exact Nat.findGreatest (fun e => ∃ G : SimpleGraph (Fin n), G.Connected ∧ ¬ HasSubgraph G H ∧ Nat.card G.edgeSet = e) (n.choose 2)

def claim_1 : Prop :=
  ∀ n, 10 ≤ n →
    ∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → G.Connected →
      exConN n (forestG [5, 5]) ≤ max (bracketThree n 10 5) (3 * n - 5) ∧
      (exConN n (forestG [5, 5]) = 3 * n - 5 →
        GraphIsoExists G (joinG (completeG 3) (unionG (completeG 2) (emptyG (n - 5)))))

end Audit.A8977
