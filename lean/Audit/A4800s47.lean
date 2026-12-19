import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s47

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

def outerBorder {L : Type} [Lattice L] [BoundedOrder L] (e x y : L) : Prop :=
  ((incomparable x e ∨ (⊥ < x ∧ x < e)) ∧ y = ⊤) ∨
  (x = ⊤ ∧ (incomparable y e ∨ (⊥ < y ∧ y < e))) ∨
  (e < x ∧ y = e) ∨ (x = e ∧ e < y)

noncomputable def lowerJoin {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T R : L → L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y
  else if incomparable x e ∧ ((⊥ < y ∧ y ≤ e) ∨ (e < y ∧ y < ⊤)) then x
  else if ((⊥ < x ∧ x ≤ e) ∨ (e < x ∧ x < ⊤)) ∧ incomparable y e then y
  else if (incomparable x e ∧ incomparable y e) ∨ (e < x ∧ e < y) then R x y
  else if outerBorder e x y then x ⊔ y
  else x ⊓ y

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (T R : L → L → L),
    e ≠ ⊥ → e ≠ ⊤ → intervalNorm ⊥ e T →
    orderedSemigroup R → (∀ x y, x ⊔ y ≤ R x y) →
    (∀ x y, incomparable x e → e ≤ y → y < ⊤ → incomparable x y) →
    (∃ z, incomparable z e) → isUni e (lowerJoin e T R) →
    (∀ x y : L, ⊥ < x → x ≤ e → ⊥ < y → y ≤ e → ⊥ < T x y) ∧
    (∀ x y : L, x < ⊤ → y < ⊤ → R x y < ⊤)

end Audit.A4800s47
