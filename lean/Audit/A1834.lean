import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1834

def determinantOfThree (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def quotientCharacteristic (p q k : Nat) (x : Int) : Int :=
  let m := (q : Int)-(k : Int)
  let repetitions := (p : Int)-2
  determinantOfThree
    (x-(m+1)) (-(repetitions*m)) (-(m-1))
    (-m) (x-repetitions*m) (-(m-1))
    (-(m-1)) (-(repetitions*(m-1))) (x-(m-1))

def printedCubic (p q k : Nat) (x : Int) : Int :=
  let m := (q : Int)-(k : Int)
  x^3-(p : Int)*m*x^2+((2*m-1)*((p : Int)-1)-1)*x-((p : Int)-2)*(m-1)

def claim_1 : Prop :=
  ∀ (p q k : Nat) (x : Int), 2 < p → 0 < k → k*p+2 < q →
    quotientCharacteristic p q k x = printedCubic p q k x

end Audit.A1834
