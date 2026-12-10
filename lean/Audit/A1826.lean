import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1826

abbrev Root := Nat × Nat

def below (a b : Root) : Bool := b.1 ≤ a.1 && a.2 ≤ b.2

def fromAntichains : List Root → List (List Root)
  | [] => [[]]
  | a::roots =>
    let rest := fromAntichains roots
    rest ++ rest.filterMap (fun s =>
      if s.any (fun b => below a b || below b a) then none else some (a::s))

def pan (roots s : List Root) : List Root :=
  let outside := roots.filter fun a => !s.any (below a)
  outside.filter (fun a => !outside.any (fun b => b != a && below b a))

def same (s t : List Root) : Bool := s.length == t.length && s.all t.contains

def check (r : Nat) : Bool :=
  let h := r+1
  let roots := (List.range h).flatMap fun j => (List.range j).map fun i => (i,j)
  (fromAntichains roots).all fun s =>
    let step := fun (row,v) _ => (pan roots row, v+row.length)
    let (half,val1) := (List.range h).foldl step (s,0)
    let (full,val2) := (List.range h).foldl step (half,val1)
    same half (s.map (fun (i,j) => (r-j,r-i))) && same full s && val2 == r*h

def claim_1 : Prop := ∀ i : Fin 5, check (i.val+1) = true

end Audit.A1826
