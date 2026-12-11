import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2374

abbrev Vertex := Nat × Nat

def pick : Nat → List Vertex → List (List Vertex)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, v::vs => pick (k+1) vs ++ (pick k vs).map (v::·)

def cyclicDist (n x y : Nat) : Nat :=
  let d := max x y-min x y
  min d (n-d)

def check (n : Nat) : Bool :=
  let vertices := ((List.range 3).map fun i => (List.range n).map (i, ·)).flatten
  let valid := fun (s : List Vertex) =>
    vertices.all fun (i,j) =>
      let dist := fun (x,y) => cyclicDist 3 i x + cyclicDist n j y
      s.contains (i,j) || s.any (fun v => dist v==1) ||
        (s.filter fun v => dist v==2).length >= 2
  let k := (n+1)/2
  (pick k vertices).any valid &&
    (List.range k).all fun j => !(pick j vertices).any valid

def claim_1 : Prop :=
  ∀ n : Nat, 3 ≤ n → check n = true

end Audit.A2374
