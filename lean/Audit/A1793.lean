import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1793

def overpartitionLists : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n=0 then [[]] else []
  | j+1, n =>
    (List.range (n/(j+1)+1)).flatMap fun copies =>
      let tails := overpartitionLists j (n-copies*(j+1))
      if copies=0 then tails else
        (tails.map fun t => List.replicate copies (j+1,false) ++ t) ++
        (tails.map fun t => (j+1,true)::(List.replicate (copies-1) (j+1,false) ++ t))

def countedWithRemovedMarks (restricted : List Nat) : Nat → Nat → Nat
  | 0, n => if n=0 then 1 else 0
  | j+1, n =>
    ((List.range (n/(j+1)+1)).map fun copies =>
      (if copies=0 ∨ (j+1) ∈ restricted then 1 else 2) *
        countedWithRemovedMarks restricted j (n-copies*(j+1))).sum

def mesCoefficient (r step first n : Nat) : Prop :=
  let progression := (List.range (n+2)).map (fun j => first+step*j)
  let actual := ((overpartitionLists n n).map fun p =>
    (progression.find? (fun x => decide ((p.filter (fun t => t.1==x)).length<r))).getD 0).sum
  let terms := (((List.range n).map (·+1)).map fun k =>
    let shift := r*(step*(k*(k-1)/2)+k*first)
    if n<shift then 0 else
      2^k * countedWithRemovedMarks (progression.take k) (n-shift) (n-shift)).sum
  actual = first*countedWithRemovedMarks [] n n + step*terms

def claim_1 : Prop := ∀ j : Fin 13,
  mesCoefficient 1 1 1 j.val ∧ mesCoefficient 2 2 1 j.val ∧ mesCoefficient 3 2 2 j.val

end Audit.A1793
