import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s10

open scoped Classical

def isTNormOn {L : Type} [Lattice L] (a b : L) (T : L → L → L) : Prop :=
  (∀ x y : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b → a ≤ T x y ∧ T x y ≤ b) ∧
  (∀ x y : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b → T x y = T y x) ∧
  (∀ x y z : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b → a ≤ z → z ≤ b → T (T x y) z = T x (T y z)) ∧
  (∀ x y z : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b → a ≤ z → z ≤ b → x ≤ y → T x z ≤ T y z) ∧
  (∀ x : L, a ≤ x → x ≤ b → T b x = x)

def isTNorm {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  isTNormOn (⊥ : L) (⊤ : L) T

def incomp {L : Type} [LE L] (x y : L) : Prop := ¬ (x ≤ y) ∧ ¬ (y ≤ x)

noncomputable def drasticOn {L : Type} [Lattice L] (a b : L) (x y : L) : L :=
  if x = b ∨ y = b then x ⊓ y else a

noncomputable def eySum {L : Type} [Lattice L] [BoundedOrder L]
    (a : L) (T1 T2 : L → L → L) (x y : L) : L :=
  if (a ≤ x ∧ x < ⊤) ∧ (a ≤ y ∧ y < ⊤) then T1 x y
  else if x < a ∧ y < a then T2 x y
  else if (x < a ∧ (a ≤ y ∧ y < ⊤)) ∨ ((a ≤ x ∧ x < ⊤) ∧ y < a) ∨ y = ⊤ ∨ x = ⊤ then x ⊓ y
  else T2 (x ⊓ a) (y ⊓ a)

noncomputable def cor2Op {L : Type} [Lattice L] [BoundedOrder L]
    (a : L) (T1 : L → L → L) (x y : L) : L :=
  if x = ⊤ ∨ y = ⊤ then x ⊓ y
  else if (x < a ∧ y < a) ∨ (x < a ∧ incomp y a) ∨ (incomp x a ∧ y < a) ∨ (incomp x a ∧ incomp y a) then ⊥
  else if (a ≤ x ∧ x < ⊤) ∧ (a ≤ y ∧ y < ⊤) then T1 x y
  else x ⊓ y ⊓ a

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L),
    a ≠ ⊥ → a ≠ ⊤ →
      ∀ (T1 : L → L → L), isTNormOn a ⊤ T1 →
        (∀ x y : L, eySum a T1 (drasticOn ⊥ a) x y = cor2Op a T1 x y) ∧
        isTNorm (cor2Op a T1)

end Audit.A4150s10
