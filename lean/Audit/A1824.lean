import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1824

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x::y::ys) :: (insertEverywhere x ys).map (y :: ·)

def permutations : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => ((permutations n).map (insertEverywhere n)).flatten

def isDerangement (p : List Nat) : Bool :=
  p.zipIdx.all fun (v,i) => v != i

def preimage (p : List Nat) (x : Nat) : Nat :=
  (p.zipIdx.find? fun (v,_) => v == x).map Prod.snd |>.getD 0

def orbit (p : List Nat) (x : Nat) : List Nat :=
  ((List.range p.length).foldl
    (fun (vs, v) _ => (v :: vs, p[v]?.getD 0)) ([], x)).1

def cycles (p : List Nat) : Nat :=
  ((List.range p.length).filter fun i => (orbit p i).all (fun v => i <= v)).length

def derangementCoefficients (n : Nat) : List (Nat × Nat × Option Nat) :=
  ((permutations n).filter isDerangement).map fun p =>
    let e := (p.zipIdx.filter (fun (v,i) => i<v)).length
    let k := (p.zipIdx.filter (fun (v,i) => preimage p i>i && i<v)).length
    let allowed := !(p.zipIdx.any (fun (v,i) => preimage p i>i && i>v))
    (cycles p,e,if allowed then some k else none)

def rowCoefficients (n : Nat) : Bool :=
  let terms := derangementCoefficients n
  (List.range (n+1)).all fun b =>
    let row := terms.filter (fun term => term.1==b)
    let gamma := (List.range (n/2+1)).map (fun k =>
      (row.filter (fun term => term.2.2==some k)).length)
    (List.range (n+1)).all fun t =>
      let lhs := (row.filter (fun term => term.2.1==t)).length
      let rhs := (gamma.zipIdx.map (fun (c,k) =>
        if k≤t then c*Nat.choose (n-2*k) (t-k) else 0)).sum
      lhs==rhs

def claim_1 : Prop := ∀ i : Fin 6, rowCoefficients (i.val+2) = true

end Audit.A1824
