import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8983

def HasSubgraph {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ f : β → α, Function.Injective f ∧ ∀ a b : β, H.Adj a b → G.Adj (f a) (f b)

def forestVertex (ks : List ℕ) := Σ i : Fin ks.length, Fin (ks.get i)

def forestRel (ks : List ℕ) (a b : forestVertex ks) : Prop :=
  a.1 = b.1 ∧ a.2.val + 1 = b.2.val

def forestG (ks : List ℕ) : SimpleGraph (forestVertex ks) := SimpleGraph.fromRel (forestRel ks)

noncomputable def exConN (n : ℕ) {β : Type} (H : SimpleGraph β) : ℕ := by
  classical
  exact Nat.findGreatest (fun e => ∃ G : SimpleGraph (Fin n), G.Connected ∧ ¬ HasSubgraph G H ∧ Nat.card G.edgeSet = e) (n.choose 2)

def bracketTwo (n m : ℕ) : ℕ :=
  (m / 2 - 1).choose 2 + ((m - 2) / 2) * (n - m / 2 + 1)

noncomputable def oddCount (ks : List ℕ) : ℕ := by
  classical
  exact (ks.filter fun k => decide (Odd k)).length

def claim_1 : Prop :=
  ∀ (m : ℕ) (ks : List ℕ), 2 ≤ m → ks.length = m → (∀ k ∈ ks, 3 ≤ k) →
  ks.Pairwise (fun a b => b ≤ a) → ∀ n, 0 < n →
    ((∀ k ∈ ks, Even k) →
      exConN n (forestG ks) = exConN n (SimpleGraph.pathGraph ks.sum) ∧
      (∀ (α : Type) (G : SimpleGraph α), Nat.card α = n →
        (G.Connected ∧ ¬ HasSubgraph G (forestG ks) ∧
          ∀ (γ : Type) (G' : SimpleGraph γ), Nat.card γ = Nat.card α → G'.Connected →
            ¬ HasSubgraph G' (forestG ks) → Nat.card G'.edgeSet ≤ Nat.card G.edgeSet) ↔
        (G.Connected ∧ ¬ HasSubgraph G (SimpleGraph.pathGraph ks.sum) ∧
          ∀ (γ : Type) (G' : SimpleGraph γ), Nat.card γ = Nat.card α → G'.Connected →
            ¬ HasSubgraph G' (SimpleGraph.pathGraph ks.sum) → Nat.card G'.edgeSet ≤ Nat.card G.edgeSet))) ∧
    (oddCount ks = 1 → 3 < ks.getD (m - 1) 0 →
      exConN n (forestG ks) =
        max ((ks.sum - 2).choose 2 + (n - ks.sum + 2)) (bracketTwo n ks.sum)) ∧
    ((∀ k ∈ ks.take (m - 1), Even k) → ks.getD (m - 1) 0 = 3 →
      exConN n (forestG ks) ≤ exConN n (SimpleGraph.pathGraph ks.sum) - 1 ∧
      exConN n (SimpleGraph.pathGraph ks.sum) - 1 =
        max (((ks.sum - 2).choose 2 + (n - ks.sum + 2)) - 1) (bracketTwo n ks.sum))

end Audit.A8983
