import Mathlib

set_option autoImplicit false

namespace Audit.A1995s1

def bracket3 (n m l : ℕ) : ℕ :=
  if n ≤ m - 1 then Nat.choose n 2
  else Nat.choose (m - 1) 2 + ((n - (m - 1)) / (l - 1)) * Nat.choose (l - 1) 2 + Nat.choose ((n - (m - 1)) % (l - 1)) 2

def bracket2 (n m : ℕ) : ℕ :=
  Nat.choose (m / 2 - 1) 2 + ((m - 2) / 2) * (n - m / 2 + 1)

def printedMax (n l : ℕ) : ℕ :=
  max (max (bracket3 n (2 * l + 1) (2 * l + 1)) (bracket3 n (2 * l + 4) 3)) (bracket2 n l + 1)

def HasSubgraph {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ f : β → α, Function.Injective f ∧ ∀ a b : β, H.Adj a b → G.Adj (f a) (f b)

def GraphIsoExists {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ e : α ≃ β, ∀ a b : α, G.Adj a b ↔ H.Adj (e a) (e b)

def IsMaximumMatching {α : Type} (G : SimpleGraph α) : Prop :=
  (∀ a b c : α, G.Adj a b → G.Adj a c → b = c) ∧ Nat.card G.edgeSet = Nat.card α / 2

def IsExtremalFor {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ¬ HasSubgraph G H ∧ ∀ (γ : Type) (G' : SimpleGraph γ), Nat.card γ = Nat.card α → ¬ HasSubgraph G' H → Nat.card G'.edgeSet ≤ Nat.card G.edgeSet

def pathG (k : ℕ) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel (fun a b : Fin k => b.val = a.val + 1)

def unionRel {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : (α ⊕ β) → (α ⊕ β) → Prop :=
  fun a b => match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | Sum.inl _, Sum.inr _ => False
    | Sum.inr _, Sum.inl _ => False

def unionG {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) :=
  SimpleGraph.fromRel (unionRel G H)

def joinRel {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : (α ⊕ β) → (α ⊕ β) → Prop :=
  fun a b => match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True

def joinG {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) :=
  SimpleGraph.fromRel (joinRel G H)

def completeG (k : ℕ) : SimpleGraph (Fin k) :=
  ⊤

def emptyG (k : ℕ) : SimpleGraph (Fin k) :=
  ⊥

def forbiddenG (l : ℕ) : SimpleGraph (Fin (2 * l + 1) ⊕ Fin 3) :=
  unionG (pathG (2 * l + 1)) (pathG 3)

def candidateC (n l : ℕ) : SimpleGraph (Fin l ⊕ (Fin 2 ⊕ Fin (n - l - 2))) :=
  joinG (completeG l) (unionG (completeG 2) (emptyG (n - l - 2)))

def claim_1 : Prop :=
  ∀ (n l : ℕ), 2 * l + 4 ≤ n →
    (∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → ¬ HasSubgraph G (forbiddenG l) → Nat.card G.edgeSet ≤ printedMax n l) ∧
    (∃ (α : Type) (G : SimpleGraph α), Nat.card α = n ∧ ¬ HasSubgraph G (forbiddenG l) ∧ Nat.card G.edgeSet = printedMax n l) ∧
    (∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → ¬ HasSubgraph G (forbiddenG l) → Nat.card G.edgeSet = printedMax n l →
      (∃ (β : Type) (G0 : SimpleGraph β), Nat.card β = n ∧ IsExtremalFor G0 (pathG (2 * l + 1)) ∧ GraphIsoExists G G0) ∨
      (∃ Mg : SimpleGraph (Fin (n - (2 * l + 3))), IsMaximumMatching Mg ∧ GraphIsoExists G (unionG (completeG (2 * l + 3)) Mg)) ∨
      GraphIsoExists G (candidateC n l)) ∧
    (¬ HasSubgraph (candidateC n l) (forbiddenG l) ∧ Nat.card ((candidateC n l).edgeSet) ≤ printedMax n l ∧ Nat.card (Fin l ⊕ (Fin 2 ⊕ Fin (n - l - 2))) = n) ∧
    (∃ Mg : SimpleGraph (Fin (n - (2 * l + 3))), IsMaximumMatching Mg ∧ ¬ HasSubgraph (unionG (completeG (2 * l + 3)) Mg) (forbiddenG l) ∧ Nat.card (Fin (2 * l + 3) ⊕ Fin (n - (2 * l + 3))) = n) ∧
    (∃ (β : Type) (G0 : SimpleGraph β), Nat.card β = n ∧ IsExtremalFor G0 (pathG (2 * l + 1)) ∧ ¬ HasSubgraph G0 (forbiddenG l))

end Audit.A1995s1
