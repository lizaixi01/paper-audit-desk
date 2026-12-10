import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1838

def pickPivot : List (List Int) → Option (Int × List Int × List (List Int))
  | [] => none
  | row::tail =>
    if row.head!≠0 then some (1,row,tail)
    else (pickPivot tail).map fun (sign,pivot,other) => (-sign,pivot,row::other)

def bareissEliminate : Nat → Int → List (List Int) → Option Int
  | 0, _, _ => some 1
  | _, _, [] => none
  | 1, _, [r] => some r.head!
  | fuel+1, prev, rows =>
    match pickPivot rows with
    | none => some 0
    | some (sign,row,remaining) =>
      let pivot := row.head!
      let numerators := remaining.map fun lower =>
        lower.tail.zipWith (fun a b => a*pivot-lower.head!*b) row.tail
      if prev=0 ∨ !(numerators.all (fun values =>
          values.all (fun value => value%prev==0))) then none
      else
        (bareissEliminate fuel pivot (numerators.map (List.map (·/prev)))).map (sign*·)

def partProfiles : List (List Nat) :=
  [[1,1],[1,3],[2,2],[1,2,2],[1,1,2,3],[2,2,2],[2,3,4]]

def squaredDistanceShift (partLabels : List Nat) (x : Int) (i j : Nat) : Int :=
  if i=j then x else if partLabels[i]! == partLabels[j]! then -4 else -1

def statedCharacteristic (parts : List Nat) (x : Int) : Int :=
  let terms := parts.map (fun count => x+4-3*(count : Int))
  let main := terms.foldl (·*·) 1
  let removeOne := (parts.zipIdx.map (fun (size,i) =>
    Int.ofNat size * ((terms.eraseIdx i).foldl (·*·) 1))).sum
  (x+4)^(parts.sum-parts.length) * (main-removeOne)

def verifyPartProfile (parts : List Nat) : Bool :=
  let n := parts.sum
  let labels := parts.zipIdx.flatMap fun (size,k) => List.replicate size k
  (List.range (n+1)).all fun j =>
    let x := (j : Int)-4
    let array := (List.range n).map fun a => (List.range n).map (squaredDistanceShift labels x a)
    bareissEliminate n 1 array==some (statedCharacteristic parts x)

def claim_1 : Prop := partProfiles.all verifyPartProfile = true

end Audit.A1838
