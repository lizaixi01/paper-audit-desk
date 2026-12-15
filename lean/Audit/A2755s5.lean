import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s5

open Set

def kPlex {V : Type} (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ x ∈ S, {w | w ∈ S ∧ (w = x ∨ ¬ G.Adj x w)}.ncard ≤ k

def nbrs {V : Type} (G : SimpleGraph V) (v : V) : Set V :=
  {w | G.Adj v w}

def nbrs2 {V : Type} (G : SimpleGraph V) (v : V) : Set V :=
  {w | w ≠ v ∧ ¬ G.Adj v w ∧ ∃ t, G.Adj v t ∧ G.Adj t w}

def succNbrs {V : Type} (G : SimpleGraph V) (η : V → ℕ) (v : V) : Set V :=
  {w | G.Adj v w ∧ η v < η w}

def succNbrs2 {V : Type} (G : SimpleGraph V) (η : V → ℕ) (v : V) : Set V :=
  {w | w ∈ nbrs2 G v ∧ η v < η w}

def seedVertexSet {V : Type} (G : SimpleGraph V) (η : V → ℕ) (v : V) : Set V :=
  {v} ∪ succNbrs G η v ∪ succNbrs2 G η v

def leaded {V : Type} (G : SimpleGraph V) (k : ℕ) (η : V → ℕ) (v : V) (S : Set V) : Prop :=
  kPlex G k S ∧ v ∈ S ∧ ∀ u ∈ S, u ≠ v → η v < η u

def maximalLeaded {V : Type} (G : SimpleGraph V) (k : ℕ) (η : V → ℕ) (v : V) (S : Set V) : Prop :=
  leaded G k η v S ∧
    ∀ S', S ⊆ S' → (∀ w ∈ S', η v ≤ η w) → kPlex G k S' → S' ⊆ S

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (η : V → ℕ), Function.Injective η →
    ∀ (k l : ℕ), 1 ≤ k → 2 * k - 1 ≤ l →
      ∀ v u : V,
        u ∈ seedVertexSet G η v →
        ( (u ∈ succNbrs G η v ∧
            (nbrs G u ∩ nbrs G v ∩ seedVertexSet G η v).ncard < l - 2 * k)
          ∨ (u ∈ succNbrs2 G η v ∧
            (nbrs G u ∩ nbrs G v ∩ seedVertexSet G η v).ncard < l - 2 * k + 2) ) →
          ∀ S : Set V, maximalLeaded G k η v S → l ≤ S.ncard → u ∉ S

end Audit.A2755s5
