import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1803

def choices : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n==0 then [[]] else []
  | m+1, n =>
    ((List.range (n/(m+1)+1)).map fun k =>
      let tails := choices m (n-k*(m+1))
      if k==0 then tails else
        (tails.map fun t => List.replicate k (m+1,false) ++ t) ++
        (tails.map fun t => (m+1,true)::(List.replicate (k-1) (m+1,false) ++ t))).flatten

def counts (restricted : List Nat) : Nat → Nat → Nat
  | 0, s => if s==0 then 1 else 0
  | m+1, s =>
    ((List.range (s/(m+1)+1)).map fun copies =>
      (if copies==0 then 1 else if !restricted.contains (m+1) then 2 else if copies==1 then 1 else 0) *
        counts restricted m (s-copies*(m+1))).sum


def key (p : Nat×Bool) : Nat := 2*p.1+if p.2 then 1 else 0

def b1 (k r : Nat) (row : List (Nat×Bool)) : Bool :=
  (row.filter (fun p => key p ≤ 2)).length < r &&
  (row.zip (row.drop (k-1))).all (fun (u,v) =>
    if u.2 then key u ≥ key v+2 else key u > key v+2)

def check (n k r : Nat) : Bool :=
  let forbidden := ((List.range n).map (·+1)).filter fun j =>
    j%(2*k) == 0 || j%(2*k) == r || j%(2*k) == 2*k-r
  ((choices n n).filter (b1 k r)).length == counts forbidden n n

def claim_1 : Prop := ∀ n : Fin 16, ∀ row : Fin 4, let (k,r) := ([(2,1),(3,1),(3,2),(4,2)] : List (Nat×Nat))[row.val]!; check n.val k r = true

end Audit.A1803
