import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s19

def IsMatching {V : Type*} [DecidableEq V] (M : Finset (V × V)) : Prop :=
  ∀ e ∈ M, e.1 ≠ e.2 ∧
    ∀ f ∈ M, f ≠ e → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def PartialTransversal {V : Type*} (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : Finset (V × V)) (φ : M → ℕ) : Prop :=
  Function.Injective φ ∧
    ∀ e : M, 1 ≤ φ e ∧ φ e ≤ n / 2 ∧ (G (φ e)).Adj e.val.1 e.val.2

def MatchingPartialTransversal {V : Type*} [DecidableEq V] (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : Finset (V × V)) (φ : M → ℕ) : Prop :=
  IsMatching M ∧ PartialTransversal n G M φ

def MaximumMatchingPartialTransversal {V : Type*} [DecidableEq V] (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : Finset (V × V)) (φ : M → ℕ) : Prop :=
  MatchingPartialTransversal n G M φ ∧
    ∀ (N : Finset (V × V)) (ψ : N → ℕ),
      MatchingPartialTransversal n G N ψ → N.card ≤ M.card

def MatchedVertex {V : Type*} (M : Finset (V × V)) (v : V) : Prop :=
  ∃ e ∈ M, e.1 = v ∨ e.2 = v

def AuxiliaryArc {V : Type*} (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : Finset (V × V)) (φ : M → ℕ) (u v : V) : Prop :=
  ∃ e : M, ∃ z : V,
    ((e.val.1 = u ∧ e.val.2 = z) ∨ (e.val.1 = z ∧ e.val.2 = u)) ∧
    v ≠ z ∧ 1 ≤ φ e ∧ φ e ≤ n / 2 ∧ (G (φ e)).Adj u v

noncomputable def AuxiliaryIndegree {V : Type*} (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : Finset (V × V)) (φ : M → ℕ) (x : V) : ℕ :=
  Nat.card {y : V // AuxiliaryArc n G M φ y x}

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
      (G : ℕ → SimpleGraph V),
    2 ≤ n → Even n → Fintype.card V = n →
    (∀ i : ℕ, i ∈ Finset.Icc 1 (n / 2) → ∀ v : V,
      n / 2 ≤ Nat.card {u : V // (G i).Adj v u}) →
    ∀ (M : Finset (V × V)) (φ : M → ℕ),
      MaximumMatchingPartialTransversal n G M φ →
      M.card = n / 2 - 1 →
      (∀ e : M, φ e ≠ 1) →
      n / 2 ≤ Nat.card {x : V // MatchedVertex M x ∧
        (n / 2 - 1) - 1 ≤ AuxiliaryIndegree n G M φ x} →
      ∃ z z' : V,
        z ≠ z' ∧
        (∀ v : V, ¬ MatchedVertex M v ↔ v = z ∨ v = z') ∧
        ∃ x y : V,
          x ≠ y ∧ x ≠ z ∧ x ≠ z' ∧ y ≠ z ∧ y ≠ z' ∧
          MatchedVertex M x ∧ MatchedVertex M y ∧
          (G 1).Adj y z ∧
          (∃ e : M,
            ((e.val.1 = x ∧ e.val.2 = y) ∨ (e.val.1 = y ∧ e.val.2 = x)) ∧ φ e = 2) ∧
          (n / 2 - 1) - 1 ≤ AuxiliaryIndegree n G M φ x

end Audit.A2897s19
