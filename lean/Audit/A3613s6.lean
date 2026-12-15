import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s6

structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {u v : V}, Adj u v → Adj v u

def SimpleGraph {V : Type*} (G : Graph V) : Prop :=
  ∀ v : V, ¬ G.Adj v v

def Bipartite {V : Type*} (G : Graph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

noncomputable def Degree {V : Type*} (G : Graph V) (v : V) : Nat :=
  Nat.card {w : V // G.Adj v w}

def Regular {V : Type*} (G : Graph V) (d : Nat) : Prop :=
  ∀ v : V, Degree G v = d

def IsHom {V W : Type*} (G : Graph V) (H : Graph W) (f : V → W) : Prop :=
  ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)

noncomputable def WeightedZ {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (act : W → ℝ) : ℝ := by
  classical
  exact ∑ f : V → W, if IsHom G H f then ∏ v : V, act (f v) else 0

def Kdd (d : Nat) : Graph (Fin (2 * d)) where
  Adj a b := (a.val < d ∧ d ≤ b.val) ∨ (b.val < d ∧ d ≤ a.val)
  symm := by
    intro a b h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h

def claim_1 : Prop :=
  ∀ (d N : Nat) (V W : Type) [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
    (G : Graph V) (H : Graph W) (act : W → ℝ),
    Fintype.card V = N →
    SimpleGraph G →
    Bipartite G →
    Regular G d →
    (∀ v : W, 0 < act v) →
      WeightedZ G H act ≤ (WeightedZ (Kdd d) H act) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s6
