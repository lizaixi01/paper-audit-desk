import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1830

def allThreeArcs (a b mask x y : Nat) : Bool :=
  if x<a ∧ a≤y then mask/3^(x*b+(y-a))%3==1
  else if y<a ∧ a≤x then mask/3^(y*b+(x-a))%3==2
  else false

def enoughDegree (edge : Nat → Nat → Bool) (count k : Nat) : Bool :=
  (List.range count).all fun x =>
    ((List.range count).filter (edge x)).length≥k &&
      ((List.range count).filter (fun y => edge y x)).length≥k

def hasDirectedTail (edge : Nat → Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | length+1, x, rest => rest.any (fun y =>
    edge x y && hasDirectedTail edge length y (rest.erase y))

def hasDirectedPath (edge : Nat → Nat → Bool) (count length : Nat) : Bool :=
  (List.range count).any (fun x =>
    hasDirectedTail edge length x ((List.range count).erase x))

def verifyDegreeOne (a b : Nat) : Bool :=
  (List.range (3^(a*b))).all fun mask =>
    let edge := allThreeArcs a b mask
    !enoughDegree edge (a+b) 1 || hasDirectedPath edge (a+b) 3

def choicesForRow : List Nat := [3,5,6,9,10,12]

def allFourRows : List (List Nat) :=
  choicesForRow.flatMap (fun a => choicesForRow.flatMap (fun b =>
    choicesForRow.flatMap (fun c => choicesForRow.map (fun d => [a,b,c,d]))))

def directionFour (rows : List Nat) (x y : Nat) : Bool :=
  if x<4 ∧ 4≤y then rows[x]!.testBit (y-4)
  else if y<4 ∧ 4≤x then !rows[y]!.testBit (x-4)
  else false

def verifyDegreeTwo : Bool :=
  allFourRows.all (fun rows =>
    let edge := directionFour rows
    !enoughDegree edge 8 2 || hasDirectedPath edge 8 7)

def claim_1 : Prop :=
  verifyDegreeOne 2 2 = true ∧ verifyDegreeOne 2 3 = true ∧ verifyDegreeOne 3 3 = true

def claim_2 : Prop := verifyDegreeTwo = true

end Audit.A1830
