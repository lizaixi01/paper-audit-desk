import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s33

open scoped Classical

def incomparable {L : Type} [Lattice L] (x y : L) : Prop := ¬x ≤ y ∧ ¬y ≤ x

def orderedSemigroup {L : Type} [Lattice L] (P : L → L → L) : Prop :=
  (∀ x y, P x y = P y x) ∧
  (∀ x y z, P (P x y) z = P x (P y z)) ∧
  (∀ x y z, y ≤ z → P x y ≤ P x z)

def isUni {L : Type} [Lattice L] (e : L) (P : L → L → L) : Prop :=
  orderedSemigroup P ∧ ∀ x, P e x = x

def intervalNorm {L : Type} [Lattice L] (a b : L) (P : L → L → L) : Prop :=
  (∀ x ∈ Set.Icc a b, P b x = x) ∧
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    P x y ∈ Set.Icc a b ∧ P x y = P y x ∧
    ∀ z ∈ Set.Icc a b, (y ≤ z → P x y ≤ P x z) ∧ P (P x y) z = P x (P y z)

noncomputable def upper {L : Type} [Lattice L] (e : L) (S : L → L → L) (x y : L) :=
  if e ≤ x ∧ e ≤ y then S x y
  else if incomparable x e ∧ e ≤ y then x
  else if e ≤ x ∧ incomparable y e then y
  else x ⊓ y ⊓ e

-- The later discussion calls the displayed upper construction a uninorm.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (T S : L → L → L),
    e ≠ ⊥ → e ≠ ⊤ → intervalNorm ⊥ e T → intervalNorm e ⊤ S →
    isUni e (upper e S)

end Audit.A4800s33
