import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s1

open scoped Classical

/-- C(L) = A(L) ∪ {0, 1}. -/
def coreSet (L : Type) [CompleteLattice L] : Set L :=
  { x : L | IsAtom x ∨ x = ⊥ ∨ x = ⊤ }

/-- A t-norm on the bounded sub-poset C(L) = A(L) ∪ {0, 1}. -/
def IsCoreTNorm {L : Type} [CompleteLattice L] (T : coreSet L → coreSet L → coreSet L) : Prop :=
  (∀ x₁ x₂ y₁ y₂ : coreSet L, x₁.1 ≤ x₂.1 → y₁.1 ≤ y₂.1 → (T x₁ y₁).1 ≤ (T x₂ y₂).1) ∧
  (∀ x y : coreSet L, T x y = T y x) ∧
  (∀ x y z : coreSet L, T (T x y) z = T x (T y z)) ∧
  (∀ x : coreSet L, T x ⟨⊤, Or.inr (Or.inr rfl)⟩ = x)

/-- The canonical t-norm T_α on C(L) parameterized by α ⊆ A(L):
T_α(x, y) = x ⊓ y if x = ⊤ or y = ⊤; x if x = y ∈ α; ⊥ otherwise. -/
noncomputable def TAlpha {L : Type} [CompleteLattice L] (α : Set L)
    (x y : coreSet L) : coreSet L :=
  if x.1 = ⊤ then y
  else if y.1 = ⊤ then x
  else if x = y ∧ x.1 ∈ α then x
  else ⟨⊥, Or.inr (Or.inl rfl)⟩

/-- Theorem 3.1 of arXiv:2412.04944v1:
For an atomistic complete lattice L, T ∈ T(C(L)) iff there exists α ⊆ A(L) with T = T_α. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L],
    IsAtomistic L →
    ∀ T : coreSet L → coreSet L → coreSet L,
      IsCoreTNorm T ↔ ∃ α : Set L, (∀ a ∈ α, IsAtom a) ∧ T = TAlpha α

end Audit.A4369s1
