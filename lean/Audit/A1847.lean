import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1847

abbrev Box := Nat × Nat

def candidateRows (n l : Nat) (rows : List Nat) : List Nat :=
  rows.filter (fun j => decide (l ≤ j ∧ j ≤ n+l))

def configurations (n : Nat) : Nat → Nat → List Nat → List (List Box)
  | 0,_,rows => if rows.isEmpty then [[]] else []
  | left+1,l,rows =>
    if rows.any (fun j => decide (j < l)) then [] else
    let allowed := candidateRows n l rows
    allowed.flatMap fun a =>
      (allowed.filter (fun b => decide (a < b))).flatMap fun b =>
        (configurations n left (l+1) ((rows.erase a).erase b)).map ((l,a)::(l,b)::·)

def dellac (n : Nat) : List (List Box) :=
  configurations n n 1 ((List.range (2*n)).map (·+1))

def seidelValues (row : Nat) : List Nat :=
  (List.range (row-1)).foldl (fun previous step =>
    (List.range ((step+3)/2)).map fun k =>
      if (step+2)%2 == 0 then (previous.drop k).sum else (previous.take (k+1)).sum) [1]

def median (n : Nat) : Nat :=
  (seidelValues (2*n+2)).head! / 2^n

def lengthValue (d : List Box) : Nat :=
  (d.map fun (l,j) => (d.filter (fun (m,k) => decide (l < m ∧ k < j))).length).sum

def coefficients (n : Nat) : List Nat :=
  let lengths := (dellac n).map lengthValue
  (List.range (n*(n-1)/2+1)).map fun r => (lengths.filter (·==r)).length

def claim_1 : Prop :=
  ([1,2,3,4,5,6] : List Nat).map median = [1,2,7,38,295,3098]

def claim_2 : Prop :=
  ([1,2,3,4] : List Nat).map coefficients =
    [[1],[1,1],[1,2,3,1],[1,3,7,10,10,6,1]]

end Audit.A1847
