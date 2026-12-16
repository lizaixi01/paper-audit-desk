import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s6

open Classical

noncomputable def qMatrix {V : Type} [Fintype V] (G : SimpleGraph V) : Matrix V V ℝ :=
  fun i j =>
    (if i = j then ((G.neighborFinset i).card : ℝ) else 0) +
      (if G.Adj i j then 1 else 0)

def IsEigenvalueOf {V : Type} [Fintype V] (M : Matrix V V ℝ) (lam : ℝ) : Prop :=
  ∃ x : V → ℝ, x ≠ 0 ∧ ∀ i : V, Matrix.mulVec M x i = lam * x i

noncomputable def spectralRadiusOf {V : Type} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sSup {r : ℝ | ∃ lam : ℝ, IsEigenvalueOf M lam ∧ r = |lam|}

noncomputable def qOf {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  spectralRadiusOf (qMatrix G)

def HasHamPath {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ f : Fin (Fintype.card V) → V,
    Function.Bijective f ∧
      ∀ i j : Fin (Fintype.card V), j.val = i.val + 1 → G.Adj (f i) (f j)

def HasHamCycle {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ f : Fin (Fintype.card V) → V,
    Function.Bijective f ∧
      ∀ i j : Fin (Fintype.card V),
        j.val = (i.val + 1) % Fintype.card V → G.Adj (f i) (f j)

def unionTwoDisjointCliques {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V,
    A.Nonempty ∧
      B.Nonempty ∧
      (∀ x : V, x ∈ A ∨ x ∈ B) ∧
      (∀ x : V, x ∈ A → x ∉ B) ∧
      ∀ x y : V,
        G.Adj x y ↔
          ((x ∈ A ∧ y ∈ A ∧ x ≠ y) ∨ (x ∈ B ∧ y ∈ B ∧ x ≠ y))

def unionTwoCliquesOneCommon {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V,
    ∃ c : V,
      c ∈ A ∧
        c ∈ B ∧
        (∀ x : V, x ∈ A ∨ x ∈ B) ∧
        (∀ x : V, x ∈ A → x ∈ B → x = c) ∧
        ∀ x y : V,
          G.Adj x y ↔
            ((x ∈ A ∧ y ∈ A ∧ x ≠ y) ∨ (x ∈ B ∧ y ∈ B ∧ x ≠ y))

def completeBipartiteGraph {V : Type} [Fintype V] (G : SimpleGraph V)
    (a b : ℕ) : Prop :=
  ∃ A B : Set V,
    (∀ x : V, x ∈ A → x ∉ B) ∧
    (∀ x : V, x ∈ A ∨ x ∈ B) ∧
    A.ncard = a ∧
    B.ncard = b ∧
    ∀ x y : V, G.Adj x y ↔ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))

def claim_1 : Prop :=
  ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    (qOf (Gᶜ) ≤ (Fintype.card V : ℝ) →
        HasHamPath G ∨
          unionTwoDisjointCliques G ∨
            (Even (Fintype.card V) ∧
              completeBipartiteGraph G (Fintype.card V / 2 - 1) (Fintype.card V / 2 + 1))) ∧
      (qOf (Gᶜ) ≤ (Fintype.card V : ℝ) - 1 →
        HasHamCycle G ∨
          unionTwoCliquesOneCommon G ∨
            (Odd (Fintype.card V) ∧
              completeBipartiteGraph G (Fintype.card V / 2) ((Fintype.card V + 1) / 2)))

end Audit.A2765s6
