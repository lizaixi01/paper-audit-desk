import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s10

def IsMatchingEdges (V : Type*) [DecidableEq V] (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∈ f → False)

def vertexCoverOfEdges (V : Type*) [DecidableEq V] (M : Finset (Sym2 V)) : Set V :=
  {v | ∃ e ∈ M, v ∈ e}

def colourSet (n : ℕ) (V : Type*) [DecidableEq V]
    (G : Fin (n / 2) → SimpleGraph V) (e : Sym2 V) : Set (Fin (n / 2)) :=
  {i | e ∈ (G i).edgeSet}

def arcRel (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : Fin (n / 2) → SimpleGraph V) (M : Finset (Sym2 V))
    (φ : Sym2 V → Fin (n / 2)) (x y : V) : Prop :=
  ∃ z : V, s(x, z) ∈ M ∧ y ≠ z ∧ s(x, y) ∈ (G (φ s(x, z))).edgeSet

def arcSet (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : Fin (n / 2) → SimpleGraph V) (M : Finset (Sym2 V))
    (φ : Sym2 V → Fin (n / 2)) : Set (V × V) :=
  {p | arcRel n V G M φ p.1 p.2}

def outArcSet (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : Fin (n / 2) → SimpleGraph V) (M : Finset (Sym2 V))
    (φ : Sym2 V → Fin (n / 2)) (x : V) : Set V :=
  {y | arcRel n V G M φ x y}

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : Fin (n / 2) → SimpleGraph V),
    2 ≤ n → Even n → Fintype.card V = n →
    (∀ i : Fin (n / 2), ∀ v : V, n / 2 ≤ ((G i).neighborSet v).ncard) →
    ∀ (M : Finset (Sym2 V)) (φ : Sym2 V → Fin (n / 2)),
      IsMatchingEdges V M →
      Function.Injective (fun e : {e // e ∈ M} => φ e.val) →
      (∀ e : Sym2 V, ∀ h : e ∈ M, e ∈ (G (φ e)).edgeSet) →
      M.card = n / 2 - 1 →
      (∀ x ∈ vertexCoverOfEdges V M,
        (n / 2 - 1 : ℕ) ≤ (outArcSet n V G M φ x).ncard) ∧
      2 * (n / 2 - 1) ^ 2 ≤ (arcSet n V G M φ).ncard

end Audit.A2897s10
