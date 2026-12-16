import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s2

def addOp {R : Type*} [AddGroup R] (f g : R → R) : R → R :=
  fun x => f x + g x

def subOp {R : Type*} [AddGroup R] (f g : R → R) : R → R :=
  fun x => f x - g x

def scaleOp {R : Type*} [CommRing R] (c : R) (f : R → R) : R → R :=
  fun x => c * f x

structure BopFamily (R : Type*) [CommRing R] where
  q : R
  op : ℤ → (R → R)

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (F : BopFamily R),
    (∀ m n : ℤ,
      subOp
        (Function.comp (F.op m) (F.op n))
        (scaleOp F.q (Function.comp (F.op (m + 1)) (F.op (n - 1)))) =
      subOp
        (scaleOp F.q (Function.comp (F.op n) (F.op m)))
        (Function.comp (F.op (n - 1)) (F.op (m + 1)))) ∧
    (∀ m : ℤ,
      Function.comp (F.op m) (F.op (m + 1)) =
      scaleOp F.q (Function.comp (F.op (m + 1)) (F.op m)))

end Audit.A3257s2
