import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s19

def modifiedBipartiteRel (n : ℕ) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | Sum.inl i, Sum.inr j => j.val ≠ i.val ∧ j.val ≠ (i.val + 1) % n
  | _, _ => False

def modifiedBipartiteGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  SimpleGraph.fromRel (modifiedBipartiteRel n)

def isMatching {V : Type} (G : SimpleGraph V) (M : Finset G.edgeSet) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ Subtype.val e₁ → v ∉ Subtype.val e₂

def isRainbow {V C : Type} (G : SimpleGraph V) (c : G.edgeSet → C) (M : Finset G.edgeSet) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → c e₁ ≠ c e₂

def claim_1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ v : Fin n ⊕ Fin n,
      ({ w : Fin n ⊕ Fin n | (modifiedBipartiteGraph n).Adj v w }).ncard = n - 2) ∧
    ∃ c : (modifiedBipartiteGraph n).edgeSet → Fin (n - 2),
      (∀ k : Fin (n - 2),
        ({ e : (modifiedBipartiteGraph n).edgeSet | c e = k }).ncard = n) ∧
      ¬ (∃ M : Finset (modifiedBipartiteGraph n).edgeSet,
        isMatching (modifiedBipartiteGraph n) M ∧
        isRainbow (modifiedBipartiteGraph n) c M ∧
        (M.card : ℝ) ≥ (n : ℝ) - (1 / 42 : ℝ) * Real.log (n : ℝ))

end Audit.A2924s19
