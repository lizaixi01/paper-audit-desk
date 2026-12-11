import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1997

def xorAdd (a b : Nat) := Nat.xor a b

def squareInEight (r : Nat) : Nat :=
  xorAdd (if r.testBit 0 then 1 else 0)
    (xorAdd (if r.testBit 1 then 4 else 0) (if r.testBit 2 then 6 else 0))

def artinSchreier (r : Nat) := xorAdd (squareInEight r) r

def imageInEight (inputs : List Nat) := (inputs.map artinSchreier).eraseDups

def claim_1 : Prop := (imageInEight [1,2,3,4,5,6,7]).length = 2^(3-1)-1
def claim_2 : Prop := (imageInEight [2,3,4,5,6,7]).length = 2^(3-1)-1
def claim_3 : Prop := ∀ r : Fin 2, (r.val^3+r.val+1)%2 ≠ 0

end Audit.A1997
