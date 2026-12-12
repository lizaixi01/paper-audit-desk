import Mathlib

set_option autoImplicit false

namespace Audit.A2541s10

inductive BTree where
| leaf : BTree
| node : Nat → BTree → BTree → BTree

def leafCount : BTree → Nat
| .leaf => 1
| .node _ t f => leafCount t + leafCount f

def internalVars : BTree → List Nat
| .leaf => []
| .node v t f => v :: (internalVars t ++ internalVars f)

def cubesOf : BTree → List (List Int)
| .leaf => [[]]
| .node v t f => ((cubesOf t).map fun p => (Int.ofNat v) :: p) ++ ((cubesOf f).map fun p => (-(Int.ofNat v)) :: p)

def litHolds (v : Nat → Bool) (l : Int) : Prop :=
  if 0 ≤ l then v l.natAbs = true else v l.natAbs = false

def cubeHolds (v : Nat → Bool) (c : List Int) : Prop :=
  ∀ l ∈ c, litHolds v l

def terminatedLine (c : List Int) : Char × List Int :=
  ('a', c ++ [0])

def figTree : BTree :=
  BTree.node 5
    (BTree.node 3 (BTree.node 7 BTree.leaf BTree.leaf) BTree.leaf)
    (BTree.node 2 BTree.leaf (BTree.node 3 (BTree.node 6 BTree.leaf BTree.leaf) BTree.leaf))

def printedCubes : List (List Int) :=
  [[5, -3], [5, 3, 7], [5, 3, -7], [-5, 2], [-5, -2, 3, -6], [-5, -2, 3, 6], [-5, -2, -3]]

def printedLines : List (Char × List Int) :=
  [('a', [5, -3, 0]), ('a', [5, 3, 7, 0]), ('a', [5, 3, -7, 0]), ('a', [-5, 2, 0]), ('a', [-5, -2, 3, -6, 0]), ('a', [-5, -2, 3, 6, 0]), ('a', [-5, -2, -3, 0])]

def claim_1 : Prop :=
  (figTree = BTree.node 5
      (BTree.node 3 (BTree.node 7 BTree.leaf BTree.leaf) BTree.leaf)
      (BTree.node 2 BTree.leaf (BTree.node 3 (BTree.node 6 BTree.leaf BTree.leaf) BTree.leaf)))
    ∧ (leafCount figTree = 7)
    ∧ (printedCubes.length = 7)
    ∧ (internalVars figTree = [5, 3, 7, 2, 3, 6])
    ∧ (∀ c, c ∈ cubesOf figTree ↔ c ∈ printedCubes)
    ∧ (printedLines = printedCubes.map terminatedLine)
    ∧ (∀ v : Nat → Bool, ∃ c, c ∈ printedCubes ∧ cubeHolds v c)
    ∧ (∀ v : Nat → Bool, ∀ c1, c1 ∈ printedCubes → ∀ c2, c2 ∈ printedCubes → cubeHolds v c1 → cubeHolds v c2 → c1 = c2)

end Audit.A2541s10
