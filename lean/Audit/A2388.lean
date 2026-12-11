import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2388

abbrev Edge := Nat × Nat
abbrev Face := Nat × Nat × Nat

def generation : Nat → Nat × List Edge × List Face
  | 0 => (3, [(0,1), (0,2), (1,2)], [(0,1,2)])
  | n+1 =>
    let (size, edges, faces) := generation n
    let (next, newEdges, newFaces) := faces.foldl
      (fun (i, es, fs) (a, b, c) =>
        (i+1, [(a,i), (b,i), (c,i)] ++ es,
          [(a,b,i), (b,c,i), (a,c,i)] ++ fs)) (size, edges, [])
    (next, newEdges, newFaces)

def cofactor (n : Nat) : List (List Int) :=
  let (size, edges, _) := generation n
  let indices := (List.range size).drop 1
  indices.map fun i => indices.map fun j =>
    if i == j then
      Int.ofNat ((edges.filter fun e => e.1 == i || e.2 == i).length)
    else if edges.contains (min i j, max i j) then -1 else 0

def exactMinor : Nat → Int → List (List Int) → Option Int
  | 0, _, _ => some 1
  | _, _, [] => none
  | 1, _, [a] => some a.head!
  | fuel+1, previous, first::rest =>
    let pivot := first.head!
    if pivot=0 ∨ previous=0 then none else
      let numerators := rest.map fun row =>
        let below := row.head!
        row.tail.zipWith (fun entry top => entry*pivot-below*top) first.tail
      if numerators.all (fun row => row.all (fun x => x%previous==0)) then
        exactMinor fuel pivot (numerators.map (List.map (·/previous)))
      else none

def printedFourfold (n : Nat) : Nat :=
  3^((3^n+3-6*n)/4)*5^((3^n-1-2*n)/4)*(3^n+5^n)^2

def matchesClosedCount (n : Nat) : Prop :=
  let matrix := cofactor n
  (exactMinor matrix.length 1 matrix).map (fun d => 4*d) = some (Int.ofNat (printedFourfold n))

def claim_1 : Prop :=
  ∀ n : Nat,
    let rows := cofactor n
    let M : Matrix (Fin rows.length) (Fin rows.length) Int :=
      fun i j => ((rows[i.val]?.getD [])[j.val]?.getD 0)
    4 * M.det = (printedFourfold n : Int)

end Audit.A2388
