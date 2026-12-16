import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s83

structure LGraph (α : Type*) where
  Adj : α → α → Prop
  symm_adj : ∀ a b, Adj a b → Adj b a

def toLGraph {α : Type*} (G : SimpleGraph α) : LGraph α where
  Adj := G.Adj
  symm_adj := fun a b h => h.symm

def completeBipartite (a b : ℕ) : LGraph (Fin a ⊕ Fin b) where
  Adj x y := (∃ i j, x = Sum.inl i ∧ y = Sum.inr j) ∨ (∃ i j, x = Sum.inr i ∧ y = Sum.inl j)
  symm_adj := by
    intro x y h
    rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
    · exact Or.inr ⟨j, i, rfl, rfl⟩
    · exact Or.inl ⟨j, i, rfl, rfl⟩

noncomputable def homCount {α β : Type*} (G : LGraph α) (H : LGraph β) : ℕ :=
  Nat.card {f : α → β // ∀ u v, G.Adj u v → H.Adj (f u) (f v)}

def TriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v w, u ≠ v → v ≠ w → u ≠ w → G.Adj u v → G.Adj v w → ¬ G.Adj u w

def claim_1 : Prop :=
  ∀ (V W : Type*) [Fintype V] [Fintype W] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : LGraph W),
    TriangleFree G →
    (homCount (toLGraph G) H : ℝ) ≤
      ∏ p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 < p.2),
        (homCount (completeBipartite (G.degree p.1) (G.degree p.2)) H : ℝ) ^
          ((1 : ℝ) / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))

end Audit.A3789s83
