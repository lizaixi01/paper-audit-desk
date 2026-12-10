import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1801

def unrestrictedRow (limit : Nat) (parts : List Nat) : List Nat :=
  parts.foldl (fun earlier d =>
    (earlier.zipIdx.foldl (fun reversed (old,k) =>
      (old + (if k<d then 0 else reversed[d-1]?.getD 0)) :: reversed) []).reverse)
    (1::List.replicate limit 0)

def withDysonNumerator (limit factorCount : Nat) (row : List Nat) : List Nat :=
  ((List.range factorCount).map (·+1)).foldl (fun earlier d =>
    (List.range (limit+1)).map fun k =>
      earlier[k]?.getD 0 +
      (if d≤k then earlier[k-d]?.getD 0 else 0) +
      (if 2*d≤k then earlier[k-2*d]?.getD 0 else 0)) row

def positiveParts (n : Nat) : List Nat := (List.range n).map (·+1)

def dysonCoefficient (n : Nat) : Nat :=
  ((List.range (n+1)).map fun j =>
    let shift := j*(j+1)
    if n<shift then 0 else
      let newLimit := n-shift
      let row := unrestrictedRow newLimit (positiveParts (2*j+1))
      (withDysonNumerator newLimit j row)[newLimit]?.getD 0).sum

def productCoefficient (n : Nat) : Nat :=
  (unrestrictedRow n ((positiveParts n).filter (fun d => d%9!=0)))[n]?.getD 0

def claim_1 : Prop := ∀ j : Fin 37, dysonCoefficient j.val = productCoefficient j.val

end Audit.A1801
