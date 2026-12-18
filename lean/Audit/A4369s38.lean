import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s38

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

/-- Equation (11) in proof of Theorem 5.1 of arXiv:2412.04944v1:
For an atomistic complete lattice L, (T_frak(L), ≤) is order-isomorphic to (T(C(L)), ≤). -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L],
    IsAtomistic L →
    Nonempty
      ({ S : L → L → L //
          ∃ T : coreSet L → coreSet L → coreSet L, IsCoreTNorm T ∧ S = extendTNorm T } ≃o
       { T : coreSet L → coreSet L → coreSet L // IsCoreTNorm T })

end Audit.A4369s38
