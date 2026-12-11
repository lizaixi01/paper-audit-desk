import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2000

def binaryCode : List Nat := [0,1]
def binaryDual : List Nat :=
  binaryCode.filter (fun a => binaryCode.all (fun b => (a*b)%2 == 0))

def annihilatorOfZeroIdeal : List Nat :=
  binaryCode.filter (fun a => ([0] : List Nat).all (fun b => (a*b)%2 == 0))

def countI : Nat := (binaryDual.filter (fun a => a == 0)).length
def countJ : Nat := (binaryCode.filter (fun a => annihilatorOfZeroIdeal.contains a)).length
def factor : ℚ := (([0] : List Nat).length : ℚ) / (binaryCode.length : ℚ)

def claim_1 : Prop := (countI : ℚ)^2 = factor^2 * countJ
def claim_2 : Prop := (countI : ℚ)^2 = factor^2 * (countJ : ℚ)^2

end Audit.A2000
