import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1796

def partitions : Nat → Nat → Nat → List (List Nat)
  | 0, _, n => if n == 0 then [[]] else []
  | l+1, cap, n =>
    ((List.range (min cap n)).map fun j =>
      (partitions l j (n-(j+1))).map ((j+1)::·)).flatten

def allowed (k r : Nat) (p : List Nat) : Bool :=
  let res := fun x => (x-1)%k+1
  p.all (fun x => res x ≤ r) &&
    (p.zip p.tail).all (fun (x,y) => x ≥ y+k && res x ≥ res y)

def gaussianCoeff : Nat → Nat → Nat → Nat
  | 0, k, d => if k == 0 && d == 0 then 1 else 0
  | n+1, 0, d => if d == 0 then 1 else 0
  | n+1, k+1, d =>
    if k > n then 0 else
      gaussianCoeff n (k+1) d +
      (if d < n-k then 0 else gaussianCoeff n k (d-(n-k)))

def denom (k : Nat) : Nat → Nat → Nat
  | 0, d => if d == 0 then 1 else 0
  | m+1, d =>
    ((List.range (d/(k*(m+1))+1)).map fun i =>
      denom k m (d-i*k*(m+1))).sum

def coefficientIdentity (k r m n : Nat) : Prop :=
  let shift := k*(m*(m-1)/2)+m
  let rhs := if n < shift then 0 else
    let d := n-shift
    ((List.range (d+1)).map fun j =>
      gaussianCoeff (m+r-1) (r-1) j * denom k m (d-j)).sum
  ((partitions m n n).filter (allowed k r)).length = rhs

def selectedParameters : List (Nat × Nat) := [(1,1),(2,1),(3,2),(3,3)]

def claim_1 : Prop := ∀ params ∈ selectedParameters, ∀ m : Fin 4, ∀ n : Fin 15,
  coefficientIdentity params.1 params.2 m.val n.val

end Audit.A1796
