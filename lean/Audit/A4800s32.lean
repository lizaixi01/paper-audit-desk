import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s32

open scoped Classical

def incomparable {L : Type} [Lattice L] (x y : L) : Prop := ¬x ≤ y ∧ ¬y ≤ x

def orderedSemigroup {L : Type} [Lattice L] (P : L → L → L) : Prop :=
  (∀ x y, P x y = P y x) ∧
  (∀ x y z, P (P x y) z = P x (P y z)) ∧
  (∀ x y z, y ≤ z → P x y ≤ P x z)

def isUni {L : Type} [Lattice L] (e : L) (P : L → L → L) : Prop :=
  orderedSemigroup P ∧ ∀ x, P e x = x

-- The fallback parameter a is not bound in the displayed formula.
noncomputable def disjForm {L : Type} [Lattice L] (e a : L) (T S : L → L → L) (x y : L) :=
  if x ≤ e ∧ y ≤ e then T x y
  else if e < x ∧ e < y then S x y
  else if (incomparable x e ∨ e < x) ∧ y ≤ e then x
  else if x ≤ e ∧ (incomparable y e ∨ e < y) then y
  else S (x ⊔ a) (y ⊔ a)

noncomputable def conjForm {L : Type} [Lattice L] (e a : L) (T S : L → L → L) (x y : L) :=
  if x < e ∧ y < e then T x y
  else if e ≤ x ∧ e ≤ y then S x y
  else if (incomparable x e ∨ x < e) ∧ e ≤ y then x
  else if e ≤ x ∧ (incomparable y e ∨ y < e) then y
  else T (x ⊓ a) (y ⊓ a)

-- Use the uninorm reading indicated by the later discussion.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e a : L) (T S : L → L → L),
    e ≠ ⊥ → e ≠ ⊤ → isUni ⊤ T → isUni ⊥ S →
    isUni e (disjForm e a T S) ∧ isUni e (conjForm e a T S)

end Audit.A4800s32
