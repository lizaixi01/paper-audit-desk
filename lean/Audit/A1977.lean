import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Audit.A1977

def factors : List (List Nat) := [[1,2],[1,2,3,4],[3,5],[4,5]]
def variableLabels : List Nat := [1,2,3,4,5]

def generators : List (List Nat) :=
  factors.foldr (fun options terms => options.flatMap (fun i => terms.map (i :: ·))) [[]]

def exponent (v : Nat) (w : List Nat) : Nat := (w.filter (· == v)).length

def inProductIdeal (w : List Nat) : Bool :=
  generators.any (fun g => variableLabels.all (fun v => decide (exponent v g ≤ exponent v w)))

def witnesses : List (List Nat) :=
  [[1,3,4],[2,3,4],[1,4,5],[2,4,5],[1,3,5],[2,3,5]]

def adjacent (i j : Nat) : Bool :=
  (i != j) && factors[i]!.any (fun v => factors[j]!.contains v)

def claim_1 : Prop :=
  ((List.range 4).flatMap (fun i =>
    ((List.range 4).filter (fun j => decide (i < j) && adjacent i j)).map (fun j => (i+1,j+1)))) =
    [(1,2),(2,3),(2,4),(3,4)] ∧
  witnesses.all (fun w => !inProductIdeal w &&
    variableLabels.all (fun i => inProductIdeal (i::w))) = true

def grow (nodes seen : List Nat) : List Nat :=
  nodes.filter (fun i => seen.contains i || seen.any (adjacent i))

def connected (nodes : List Nat) : Bool :=
  match nodes with
  | [] => false
  | first::_ =>
    ((List.range 4).foldl (fun seen _ => grow nodes seen) [first]).length == nodes.length

def connectedLabels : List (List Nat) :=
  (((List.range 16).map (fun mask => (List.range 4).filter mask.testBit)).filter connected).map
    (fun nodes => variableLabels.filter (fun v => nodes.any (fun j => factors[j]!.contains v)))

def printedLabels : List (List Nat) := [[1,2],[1,2,3,4],[3,5],[4,5],[3,4,5],[1,2,3,4,5]]

def claim_2 : Prop :=
  connectedLabels.all printedLabels.contains = true ∧
  printedLabels.all connectedLabels.contains = true

end Audit.A1977
