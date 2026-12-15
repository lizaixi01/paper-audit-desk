import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s6

def IsMatchingGraph {V : Type*} (M : SimpleGraph V) : Prop :=
  ∀ x y z : V, M.Adj x y → M.Adj x z → y = z

def IsPartialTransversal {V : Type*} {k : Nat} (G : Fin k → SimpleGraph V)
    (M : SimpleGraph V) (φ : V → V → Fin k) : Prop :=
  IsMatchingGraph M ∧
  (∀ x y : V, φ x y = φ y x) ∧
  (∀ x y : V, M.Adj x y → (G (φ x y)).Adj x y) ∧
  (∀ x y u v : V, M.Adj x y → M.Adj u v → φ x y = φ u v →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u))

noncomputable def EdgeCount {V : Type*} (M : SimpleGraph V) : Nat :=
  Nat.card {e : Sym2 V // e ∈ M.edgeSet}

def DArc {V : Type*} {k : Nat} (G : Fin k → SimpleGraph V)
    (M : SimpleGraph V) (φ : V → V → Fin k) (x y : V) : Prop :=
  ∃ z : V, M.Adj x z ∧ y ≠ z ∧ (G (φ x z)).Adj x y

noncomputable def DIndegree {V : Type*} {k : Nat} (G : Fin k → SimpleGraph V)
    (M : SimpleGraph V) (φ : V → V → Fin k) (x : V) : Nat :=
  Nat.card {u : V // DArc G M φ u x}

def VertexInGraph {V : Type*} (M : SimpleGraph V) (x : V) : Prop :=
  ∃ y : V, M.Adj x y

def claim_1 : Prop :=
  ∀ (n : Nat) (V : Type) [Fintype V] [DecidableEq V],
    n ≥ 2 → Even n → Fintype.card V = n →
    ∀ (G : Fin (n / 2) → SimpleGraph V),
      (∀ (i : Fin (n / 2)) (v : V), n / 2 ≤ Nat.card {y : V // (G i).Adj v y}) →
      ∀ (M : SimpleGraph V) (φ : V → V → Fin (n / 2)),
        IsPartialTransversal G M φ →
        EdgeCount M = n / 2 - 1 →
        n / 2 ≤ Nat.card {x : V // VertexInGraph M x ∧
          (((n / 2 - 1 : Nat) : Int) - 1 ≤ (DIndegree G M φ x : Int))}

end Audit.A2897s6
