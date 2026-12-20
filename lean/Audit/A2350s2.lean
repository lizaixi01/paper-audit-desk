import Mathlib.Data.List.FinRange

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2350s2

def weight (v : ℕ) : ℕ := ((List.range 5).filter fun j => v.testBit j).length
def vertices : List (Fin 32) := (List.finRange 32).filter fun v => weight v.val % 2 == 0
def edge (x y : Fin 32) : Bool := weight (Nat.xor x.val y.val) == 4
def Z : List (Fin 32) := [0,3,12,17,24]
def eqClass (x : Fin 32) : List (Fin 32) :=
  vertices.filter fun y => Z.all (fun z => edge x z == edge y z)
def claim_1 : Prop := eqClass 3 = [3] ∧ eqClass 12 = [20]

end Audit.A2350s2
