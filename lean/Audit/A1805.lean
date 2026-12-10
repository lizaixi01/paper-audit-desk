import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1805

def choices : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n==0 then [[]] else []
  | m+1, n =>
    ((List.range (n/(m+1)+1)).map fun k =>
      let tails := choices m (n-k*(m+1))
      if k==0 then tails else
        (tails.map fun t => List.replicate k (m+1,false) ++ t) ++
        (tails.map fun t => List.replicate (k-1) (m+1,false) ++ (m+1,true)::t)).flatten

def counts (restricted : List Nat) : Nat → Nat → Nat
  | 0, s => if s==0 then 1 else 0
  | m+1, s =>
    ((List.range (s/(m+1)+1)).map fun copies =>
      (if copies==0 then 1 else if !restricted.contains (m+1) then 2
       else if copies==1 then 1 else 0) *
        counts restricted m (s-copies*(m+1))).sum


def partKey (p : Nat×Bool) : Nat := 2*p.1 - (if p.2 then 1 else 0)

def admissible (k r : Nat) (p : List (Nat×Bool)) : Bool :=
  let small := (p.filter (fun a => a.1 ≤ 1)).length
  let distance := (p.zip (p.drop (k-1))).all fun (a,b) =>
    if a.2 then partKey a ≥ partKey b+2 else partKey a > partKey b+2
  let bands := ((p.zip (p.drop (k-2))).zipIdx).filter fun ((a,b),_) =>
    if a.2 then partKey a < partKey b+2 else partKey a ≤ partKey b+2
  let exceptional := small != r || p.contains (1,true) ||
    bands.any (fun ((a,_),_) => partKey a < 3)
  distance && small ≤ r && exceptional &&
    bands.all fun ((_,b),i) =>
      let t := (((p.drop i).take (k-1)).map Prod.fst).sum
      let bars := (p.filter (fun a => a.2 && partKey a ≥ partKey b)).length
      t%2 == (r-1+bars)%2

def check (n k r : Nat) : Bool :=
  let modulus := 2*k-1
  let restricted := ((List.range n).map (·+1)).filter
    (fun j => j%modulus == 0 || j%modulus == r || j%modulus == modulus-r)
  counts restricted n n == ((choices n n).filter (admissible k r)).length

def claim_1 : Prop := ∀ n : Fin 17, ∀ row : Fin 4, let (k,r) := ([(3,1),(3,2),(4,2),(4,3)] : List (Nat×Nat))[row.val]!; check n.val k r = true

end Audit.A1805
