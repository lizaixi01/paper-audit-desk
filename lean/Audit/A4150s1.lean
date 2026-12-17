import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s1

open scoped Classical

def isTNormOn {L : Type} [Lattice L] (a b : L) (T : L → L → L) : Prop :=
  (∀ x y : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b → a ≤ T x y ∧ T x y ≤ b) ∧
  (∀ x y : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b → T x y = T y x) ∧
  (∀ x y z : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b → a ≤ z → z ≤ b → T (T x y) z = T x (T y z)) ∧
  (∀ x y z : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b → a ≤ z → z ≤ b → x ≤ y → T x z ≤ T y z) ∧
  (∀ x : L, a ≤ x → x ≤ b → T b x = x)

def meetTNorm {L : Type} [Lattice L] (x y : L) : L := x ⊓ y

noncomputable def drasticTNorm {L : Type} [Lattice L] (a b : L) (x y : L) : L :=
  if x = b ∨ y = b then x ⊓ y else a

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a b : L), a ≤ b →
    isTNormOn a b meetTNorm ∧
    isTNormOn a b (drasticTNorm a b) ∧
    ∀ (T : L → L → L), isTNormOn a b T →
      (∀ x : L, a ≤ x → x ≤ b → T a x = a) ∧
      (∀ x y : L, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
        drasticTNorm a b x y ≤ T x y ∧ T x y ≤ meetTNorm x y)

end Audit.A4150s1
