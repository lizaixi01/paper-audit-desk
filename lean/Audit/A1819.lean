import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1819

abbrev Graph := List (Nat×Nat)
abbrev Poly := List Int

def plus (a b : Poly) : Poly :=
  (List.range (max a.length b.length)).map (fun i => a[i]?.getD 0+b[i]?.getD 0)

def timesLinear (a : Poly) (c d : Int) : Poly :=
  plus (a.map (c*·)) (0 :: a.map (d*·))

def det : Nat → List (List (Int×Int)) → Poly
  | 0,_ => [1]
  | _+1,[] => [1]
  | n+1,row::tail =>
    row.zipIdx.foldl (fun acc ((a,b),i) =>
      let sub := det n (tail.map (fun r => r.take i ++ r.drop (i+1)))
      let s : Int := (-1)^i
      plus acc (timesLinear sub (s*a) (s*b))) []

def check (n : Nat) (g : Graph) : Bool :=
  let ids := List.range n
  ids.all fun x => ids.all fun y =>
    let a := (ids.erase y).map fun i => (ids.erase x).map fun j =>
      if i==j then (Int.ofNat (g.filter (fun (u,v) => u==i || v==i)).length,1) else
        (if g.contains (min i j,max i j) then -1 else 0,0)
    let s : Int := (-1)^(x+y)
    let poly := ((det (n-1) a).map (s*·)).reverse.dropWhile (· == 0)
    !poly.isEmpty && poly.all (· > 0)

def graphForMask (n mask : Nat) : Graph :=
  let all := (List.range n).flatMap (fun y => (List.range y).map (fun x => (x,y)))
  (all.zipIdx.filter (fun item => mask.testBit item.2)).map Prod.fst

def connectedSmall (n : Nat) (g : Graph) : Bool :=
  let ids := List.range n
  let reached := (List.range n).foldl (fun seen _ => ids.filter (fun v =>
    seen.contains v || seen.any (fun u => g.contains (min u v,max u v)))) [0]
  reached.length == n

def claim_1 : Prop := ∀ index : Fin 4, let n := index.val+1;
  (List.range (2^(n*(n-1)/2))).all (fun mask =>
    let g := graphForMask n mask
    !connectedSmall n g || check n g) = true

end Audit.A1819
