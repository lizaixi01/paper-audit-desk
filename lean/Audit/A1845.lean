import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A1845

abbrev GraphEdges := List (Nat × Nat)

def edgeBetween (edges : GraphEdges) (u v : Nat) : Bool :=
  edges.contains (u,v) || edges.contains (v,u)

def eccentricityAt (n : Nat) (edges : GraphEdges) (u : Nat) : Nat :=
  let vertices := List.range n
  let (_,radius) := vertices.foldl (fun (reached,steps) _ =>
    if reached.length == n then (reached,steps) else
      (vertices.filter (fun v => reached.contains v || reached.any (edgeBetween edges v)),steps+1))
    ([u],0)
  radius

def meanEccentricity (n : Nat) (edges : GraphEdges) : ℚ :=
  ((((List.range n).map (eccentricityAt n edges)).sum : Nat) : ℚ) / n

def pathThree : GraphEdges := [(0,1),(1,2)]

def twoArms : GraphEdges := pathThree ++ [(0,3),(0,4)]

def movedArm : GraphEdges := pathThree ++ [(0,3),(3,4)]

def lollipopTwelveEight : GraphEdges :=
  ((List.range 8).flatMap fun v => (List.range v).map fun u => (u,v))
    ++ [(7,8),(8,9),(9,10),(10,11)]

def claim_1 : Prop :=
  meanEccentricity 3 ((0,2)::pathThree) ≥ meanEccentricity 3 pathThree

def claim_2 : Prop :=
  meanEccentricity 5 movedArm - meanEccentricity 5 twoArms = (1 : ℚ) + 1 - 1

def claim_3 : Prop :=
  meanEccentricity 12 lollipopTwelveEight * 8 =
    ((12 - 8 - 2) * meanEccentricity (12 - 8 - 2) [(0,1)] + (12 - 8 + 1) * (8 - 2)) * 8 / 12

end Audit.A1845
