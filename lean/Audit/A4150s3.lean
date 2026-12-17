import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s3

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

noncomputable def samingerSum {L : Type} [Lattice L] [BoundedOrder L]
    (a : L) (T1 T2 : L → L → L) (x y : L) : L :=
  if a ≤ x ∧ a ≤ y then T1 x y
  else if x ≤ a ∧ y ≤ a then T2 x y
  else x ⊓ y

def condII {L : Type} [Lattice L] [BoundedOrder L] (a : L) : Prop :=
  ∀ x : L,
    (incomp x a → ∀ y : L, a ≤ y → y < ⊤ → incomp x y) ∧
    (incomp x a → ∀ y : L, ⊥ < y → y ≤ a → incomp x y)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L),
    a ≠ ⊥ → a ≠ ⊤ →
      ∀ (T1 T2 : L → L → L),
        isTNormOn a ⊤ T1 → isTNormOn ⊥ a T2 →
          (isTNorm (samingerSum a T1 T2) ↔ condII a)

end Audit.A4150s3
