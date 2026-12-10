import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1832

def minDegree (n k a parity : Nat) : Nat :=
  (List.range k).foldl (fun v i =>
    let j := k-1-i
    if i>a || j>n-a then v else
      min v (if (i+1)%2 == parity then a-i else n-a-j)) n

def codegree (n k : Nat) : Nat :=
  (List.range (n-1)).foldl (fun best i =>
    let a := i+1
    let even := if a%2 == 1 then minDegree n k a 0 else 0
    let odd := if a%2 != (n/k)%2 then minDegree n k a 1 else 0
    max best (max even odd)) 0

def check (k quotient : Nat) : Bool :=
  let n := k*quotient
  let offset := if k%4 == 0 && quotient%2 == 1 then 4
    else if k%2 == 1 && n%2 == 1 then if (n-1)/2%2 == 1 then 3 else 1
    else 2
  codegree n k == (n-2*k+offset)/2

def claim_1 : Prop :=
  ([2,3,4,5] : List Nat).all (fun k =>
    (List.range (if k < 4 then 4 else 3)).all (fun i => check k (i+2))) = true

end Audit.A1832
