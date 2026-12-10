import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A1791

def partitionRow (limit : Nat) : List Nat :=
  ((List.range limit).map (·+1)).foldl (fun previous part =>
    let filled := (previous.zipIdx.foldl (fun reversed (count,n) =>
      (count + (if n<part then 0 else reversed[part-1]?.getD 0)) :: reversed) []).reverse
    if false then filled.zipIdx.map fun (count,n) =>
      count + (if n<part then 0 else filled[n-part]?.getD 0)
    else filled) (1::List.replicate limit 0)

def clearedTuran (a b c d : Int) : Int :=
  4*(b*b-a*c)*(c*c-b*d)-(b*c-a*d)^2

def paperInequality (n : Nat) : Prop :=
  let row := partitionRow 112
  let a := Int.ofNat (row[n-1]?.getD 0)
  let b := Int.ofNat (row[n]?.getD 0)
  let c := Int.ofNat (row[n+1]?.getD 0)
  let d := Int.ofNat (row[n+2]?.getD 0)
  0<b ∧ 0<c ∧ 0<clearedTuran a b c d

def claim_1 : Prop := ∀ j : Fin 16, paperInequality (95+j.val)

end Audit.A1791
