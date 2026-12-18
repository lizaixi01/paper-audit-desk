import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s5

/-- C(L) = A(L) ∪ {0, 1}. -/
def coreSet (L : Type) [CompleteLattice L] : Set L :=
  { x : L | IsAtom x ∨ x = ⊥ ∨ x = ⊤ }

/-- A t-norm on the bounded sub-poset C(L) = A(L) ∪ {0, 1}. -/
def IsCoreTNorm {L : Type} [CompleteLattice L] (T : coreSet L → coreSet L → coreSet L) : Prop :=
  (∀ x₁ x₂ y₁ y₂ : coreSet L, x₁.1 ≤ x₂.1 → y₁.1 ≤ y₂.1 → (T x₁ y₁).1 ≤ (T x₂ y₂).1) ∧
  (∀ x y : coreSet L, T x y = T y x) ∧
  (∀ x y z : coreSet L, T (T x y) z = T x (T y z)) ∧
  (∀ x : coreSet L, T x ⟨⊤, Or.inr (Or.inr rfl)⟩ = x)

/-- κ(x) = {u ∈ C(L) \ {0} | u ≤ x}, viewed as a subset of C(L). -/
def kappa {L : Type} [CompleteLattice L] (x : L) : Set (coreSet L) :=
  { u : coreSet L | u.1 ≠ ⊥ ∧ u.1 ≤ x }

/-- Extended operation Tbar(x, y) = ⨆ u ∈ κ(x), ⨆ v ∈ κ(y), T(u, v). -/
noncomputable def extendTNorm {L : Type} [CompleteLattice L]
    (T : coreSet L → coreSet L → coreSet L) (x y : L) : L :=
  ⨆ u ∈ kappa x, ⨆ v ∈ kappa y, (T u v).1

/-- The set A(x) = {a ∈ A(L) | a ≤ x} of atoms below x. -/
def atomsBelow {L : Type} [CompleteLattice L] (x : L) : Set L :=
  { a : L | IsAtom a ∧ a ≤ x }

/-- A subset S of a complete lattice L is independent if for all a ∈ S, a ⊓ sSup (S \ {a}) = ⊥. -/
def IsIndependent {L : Type} [CompleteLattice L] (S : Set L) : Prop :=
  ∀ a ∈ S, a ⊓ sSup (S \ {a}) = ⊥

/-- B is a maximal independent subset of A. -/
def IsMaximalIndependentIn {L : Type} [CompleteLattice L] (A B : Set L) : Prop :=
  B ⊆ A ∧ IsIndependent B ∧ ∀ C : Set L, B ⊆ C → C ⊆ A → IsIndependent C → C = B

/-- Proposition 4.1 of arXiv:2412.04944v1:
For an atomistic complete lattice L and T ∈ T(C(L)), x ∈ I_{Tbar}(L) \ {0, 1} iff
there exists a maximal independent subset Bx of A(x) with T(u, u) = u for all u ∈ Bx. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L],
    IsAtomistic L →
    ∀ T : coreSet L → coreSet L → coreSet L,
      IsCoreTNorm T →
      ∀ x : L,
        (extendTNorm T x x = x ∧ x ≠ ⊥ ∧ x ≠ ⊤) ↔
        ∃ Bx : Set L,
          IsMaximalIndependentIn (atomsBelow x) Bx ∧
          ∀ u : coreSet L, u.1 ∈ Bx → (T u u).1 = u.1

end Audit.A4369s5
