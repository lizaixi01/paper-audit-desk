import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Field.Rat

set_option autoImplicit false

namespace Audit.A1818

abbrev Edge := Nat × Nat

def complete (parts : List Nat) : List Edge :=
  let vs := List.range parts.length
  (vs.map fun a => (vs.filter fun b =>
    a < b && parts[a]?.getD 0 != parts[b]?.getD 0).map fun b => (a,b)).flatten

def labels (size : Nat) (forest : List Edge) : List Nat :=
  forest.foldl (fun tags (a,b) =>
    let old := tags[b]?.getD 0
    let new := tags[a]?.getD 0
    tags.map fun x => if x==old then new else x) (List.range size)

def components (size : Nat) (forest : List Edge) : List (List Nat) :=
  let tags := labels size forest
  ((List.range size).filter fun c => tags.contains c).map fun c =>
    (List.range size).filter fun v => tags[v]?.getD size == c

def weight (edges : List Edge) (a b : List Nat) : Nat :=
  (edges.filter fun (u,v) =>
    (a.contains u && b.contains v) || (a.contains v && b.contains u)).length

def treeMinor (parts : List Nat) (edges forest : List Edge) : List (List Int) :=
  let cc := components parts.length forest
  let kept := cc.drop 1
  kept.map fun a => kept.map fun b =>
    if a==b then Int.ofNat ((cc.map fun c => if a==c then 0 else weight edges a c).sum)
    else -Int.ofNat (weight edges a b)

def det : Nat → List (List Int) → Int
  | 0, _ => 1
  | _+1, [] => 1
  | n+1, row::rows =>
    (row.zipIdx.map fun (a,j) =>
      if a == 0 then 0
      else (if j%2==0 then a else -a) *
        det n (rows.map fun r => r.eraseIdx j)).sum

def treeCount (parts : List Nat) (edges forest : List Edge) : Int :=
  let matrix := treeMinor parts edges forest
  det matrix.length matrix

def check (m n p : Nat) : Bool :=
  let parts := List.replicate m 0 ++ List.replicate n 1
  let edges := (complete parts).filter fun (u,v) => !(u<p && v==m+u)
  let a := m*n-m-n
  treeCount parts edges [] * Int.ofNat (m*n) ==
    Int.ofNat ((a+p)*a^(p-1)*m^(n-p)*n^(m-p))

def claim_1 : Prop := (([(2,3,1),(3,2,2),(3,3,1),(3,3,2),(3,3,3),(3,4,2),(4,3,3)] :
      List (Nat × Nat × Nat)).all fun (m,n,p) => check m n p) = true

end Audit.A1818
