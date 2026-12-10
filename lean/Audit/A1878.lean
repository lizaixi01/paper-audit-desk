import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1878

def allBinaryRows : List (Bool × Bool) :=
  [(false,false),(true,false),(false,true),(true,true)]

def spanOfOneRow (x y : Bool) : List (Bool × Bool) :=
  [(false,false),(x,y)].eraseDups

def claim_1 : Prop :=
  ∀ (x y : Bool), (spanOfOneRow x y).length = 2^1

def rankCoefficient (row : Bool × Bool) : ℚ :=
  ((if row.1 then 0 else 1) : ℚ) - (if row.2 then 0 else 1)

def expectedOne (x : ℚ) : ℚ :=
  ((allBinaryRows.map (fun row => rankCoefficient row * x)).sum)/4

def expectedTwo (x y : ℚ) : ℚ :=
  ((allBinaryRows.map (fun row => rankCoefficient row * x * (rankCoefficient row * y))).sum)/4

def claim_2 : Prop :=
  (∀ x : ℚ, expectedOne x = 0) ∧
    (∀ x y : ℚ, expectedTwo x y - expectedOne x * expectedOne y = x*y/2)

def triplesOfEight : List (List Nat) :=
  (List.range 8).flatMap fun c => (List.range c).flatMap fun b =>
    (List.range b).map fun a => [a,b,c]

def blockValue (triple : List Nat) : Int :=
  match (triple.filter (fun v => decide (v<4))).length with
  | 0 => 2
  | 1 => -1
  | 2 => 1
  | _ => -2

def overlapWeights : List Int :=
  (List.range 4).map fun s =>
    (triplesOfEight.map fun a =>
      (triplesOfEight.map fun b =>
        if (a.filter b.contains).length == s then blockValue a*blockValue b else 0).sum).sum

def rawCov (alpha beta A : ℚ) : ℚ :=
  let B := (1+2*alpha)*(1+2*beta)
  (overlapWeights[0]! : ℚ)*B^3*A^26 +
  (overlapWeights[1]! : ℚ)*2*B^2*A^27 +
  (overlapWeights[2]! : ℚ)*4*B*A^28 +
  (overlapWeights[3]! : ℚ)*8*A^29

def claim_3 : Prop :=
  overlapWeights = [-80,240,-240,80] ∧
    ∀ alpha beta : ℚ,
      let A := 1+alpha+beta+2*alpha*beta
      alpha^3*beta^3*rawCov alpha beta A = 80*alpha^3*beta^3*A^26

end Audit.A1878
