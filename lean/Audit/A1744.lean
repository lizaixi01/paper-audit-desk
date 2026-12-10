import Mathlib.Data.Fin.Basic

set_option autoImplicit false

namespace Audit.A1744

abbrev SierpinskiVertex := List (Fin 3)

def sierpinskiWords : Nat → List SierpinskiVertex
  | 0 => [[]]
  | k+1 => (List.finRange 3).flatMap (fun d => (sierpinskiWords k).map (d :: ·))

def sierpinskiAdj : SierpinskiVertex → SierpinskiVertex → Bool
  | a::xs, b::ys =>
    if a = b then sierpinskiAdj xs ys else
      xs.length == ys.length && xs.all (· == b) && ys.all (· == a)
  | _, _ => false

def walkTo (u v : SierpinskiVertex) : List SierpinskiVertex → Bool
  | [] => u == v
  | w::ws => sierpinskiAdj u w && walkTo w v ws

def canReach (k : Nat) (u v : SierpinskiVertex) : Nat → Bool
  | 0 => u == v
  | steps+1 =>
    u == v || (sierpinskiWords k).any (fun w => sierpinskiAdj u w && canReach k w v steps)

def claim_1 : Prop :=
  ∀ k : Nat, ∀ i j : Fin 3, ∀ s t : SierpinskiVertex,
    i ≠ j → s.length = k → t.length = k →
    ∀ path : List SierpinskiVertex, walkTo (j::s) (i::t) path = true →
    canReach (k+1) (j::s) (i::t) (path.length-1) = false →
    i :: List.replicate k j ∈ ((j::s)::path) ∧
    j :: List.replicate k i ∈ ((j::s)::path)

end Audit.A1744
