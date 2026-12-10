import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1835

def matrixEntry (n : Nat) (c d : Int) (i j : Nat) : Int :=
  ((i : Int)^2+c*i*j+d*(j : Int)^2)^(n-2)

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

def checkedSunCase (n : Nat) (c d : Int) : Prop :=
  let grid := (List.range n).map fun i => (List.range n).map (matrixEntry n c d i)
  let rem := (bareissEliminate n 1 grid).map (fun result => result % Int.ofNat (n*n))
  rem=some 0

def originalCases : List (Nat × Int × Int) :=
  [(4,0,1),(4,-1,-2),(5,1,2),(6,-2,3),(7,-1,3),(8,2,-1),(9,1,1),(11,1,2)]

def claim_1 : Prop :=
  ∀ k : Fin 8, let (n,c,d) := originalCases[k.val]!; checkedSunCase n c d

end Audit.A1835
