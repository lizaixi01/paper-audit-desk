import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Field.Rat

set_option autoImplicit false

namespace Audit.A1816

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


def ratDet : Nat → List (List ℚ) → ℚ
  | 0, _ => 1
  | _+1, [] => 1
  | n+1, row::rows =>
    (row.zipIdx.map fun (a,j) =>
      (if j%2==0 then a else -a) *
        ratDet n (rows.map fun r => r.eraseIdx j)).sum

def cast (x : Nat) : ℚ := Int.ofNat x

def check (parts : List Nat) (forest : List Edge) : Bool :=
  let n := parts.length
  let s := parts.foldl max 0 + 1
  let range := List.range s
  let ns := range.map fun i => (parts.filter (·==i)).length
  let counts := (components n forest).map fun vs =>
    range.map fun i => (vs.filter fun v => parts[v]?.getD s==i).length
  let alphas := counts.map fun c => ((ns.zip c).map fun (ni,x) => (n-ni)*x).sum
  let z := range.map fun i => range.map fun j =>
    (if i==j then 1 else 0) - ((counts.zip alphas).map fun (c,a) =>
      cast ((c[j]?.getD 0)*(c.sum-c[i]?.getD 0))/cast a).sum
  let total : ℚ := treeCount parts (complete parts) forest
  let product := cast (alphas.foldl (·*·) 1)
  range.all fun i => range.all fun j =>
    let sign : ℚ := if (i+j)%2==0 then 1 else -1
    let c := sign*ratDet (s-1) ((z.eraseIdx i).map fun row => row.eraseIdx j)
    decide (c*product = total * cast ((ns[i]?.getD 0)*(n-ns[j]?.getD 0)))

def claim_1 : Prop := (([([0,1,2],[]),([0,1,2],[(0,1)]),([0,0,1,2],[(0,2),(1,3)]),
       ([0,0,1,1,2],[(0,2),(0,4)]),([0,0,1,1],[(0,2),(1,3)]),
       ([0,1,2,3,3],[(0,1),(0,3),(2,4)])] : List (List Nat × List Edge)).all
      fun (p,f) => check p f) = true

end Audit.A1816
