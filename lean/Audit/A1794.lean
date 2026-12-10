import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A1794

def parameterList : List (Nat × Nat × Nat) := [(5,1,1),(7,1,1),(5,2,1),(5,1,2),(7,2,1)]

def unsignedRow (n : Nat) : List Nat :=
  (List.range n).foldl (fun row i =>
    (List.range (i+2)).map (fun j =>
      (if j=0 then 0 else row[j-1]?.getD 0) + i*row[j]?.getD 0)) [1]

def finiteValuation (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, v => if v≠0 ∧ v%p=0 then finiteValuation p fuel (v/p)+1 else 0

def valuationBranch (params : Nat × Nat × Nat) (k : Nat) : Prop :=
  let (p,a,n) := params
  let m := a*p^n
  let row := unsignedRow m
  let x := finiteValuation p 100 (row[m-k]?.getD 0)
  let y := finiteValuation p 100 (row[m-k+1]?.getD 0)
  let z := finiteValuation p 100 (m-k)
  if y≤2*n-1 then x=y+z+n else x≥z+3*n

def claim_1 : Prop :=
  ∀ params ∈ parameterList, ∀ k < params.2.1*params.1^params.2.2,
    k%2=1 → valuationBranch params k

end Audit.A1794
