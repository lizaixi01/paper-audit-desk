import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4159

def f16Xt (x : Nat) : Nat :=
  if 16 <= 2 * x then (2 * x - 16) ^^^ 3 else 2 * x

def f16MulAux : Nat -> Nat -> Nat -> Nat
  | 0, x, y => 0
  | n + 1, x, y =>
      let r := f16MulAux n (f16Xt x) (y / 2)
      if y % 2 = 1 then r ^^^ x else r

def f16Mul (x y : Nat) : Nat := f16MulAux 5 x y

def f16Sq (x : Nat) : Nat := f16Mul x x

def lrcAffineCount : Nat :=
  ((List.range 16).map fun x =>
    ((List.range 16).filter fun y =>
      let X := (f16Sq x) ^^^ x
      let Y := (f16Sq y) ^^^ y
      ((f16Sq X) ^^^ (f16Mul X Y) ^^^ (f16Sq Y) ^^^ 2) == 0).length).sum

def claim_1 : Prop := lrcAffineCount = 36

theorem refute_claim_1 : ¬ claim_1 := by
  unfold claim_1 lrcAffineCount f16Sq f16Mul f16MulAux f16Xt
  decide

end Audit.A4159
