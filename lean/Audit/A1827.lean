import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1827

abbrev Edge := Nat × Nat

def trees : Nat → List (List Edge)
  | 0 => [[]]
  | n+1 => (trees n).flatMap fun e => (List.range (n+1)).map fun p => (p,n+1)::e

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a::xs =>
    let rest := subsets xs
    rest ++ rest.map (a::·)

def layers (edges : List Edge) : Nat → List Nat → List Nat
  | 0, _ => []
  | f+1, rem =>
    let active := edges.filter (fun (p,c) => rem.contains p && rem.contains c)
    let leaves := rem.filter fun v => !active.any (fun (p,_) => p == v)
    let next := rem.filter fun v =>
      !leaves.contains v && !active.any (fun (p,c) => p == v && leaves.contains c)
    leaves ++ layers edges f next

def check (n : Nat) (e : List Edge) : Bool :=
  let independent := fun (s : List Nat) =>
     e.all (fun (p,c) => !s.contains p || !s.contains c)
  let vertices := List.range n
  let selected := layers e n vertices
  let maximum := ((subsets vertices).filter independent).foldl
    (fun m s => max m s.length) 0
  independent selected && selected.length == maximum

def claim_1 : Prop := ∀ i : Fin 7, (trees i.val).all (check (i.val+1)) = true

end Audit.A1827
