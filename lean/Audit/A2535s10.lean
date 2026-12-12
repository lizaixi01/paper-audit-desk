import Mathlib

set_option autoImplicit false

namespace Audit.A2535s10

inductive BranchTree where
  | leaf : BranchTree
  | node (index : ℕ) (falseBranch : BranchTree) (trueBranch : BranchTree) : BranchTree

def leafCount : BranchTree → ℕ
  | .leaf => 1
  | .node _ falseBranch trueBranch => leafCount falseBranch + leafCount trueBranch

def figureTree : BranchTree :=
  .node 5 (.node 2 (.node 3 .leaf (.node 6 .leaf .leaf)) .leaf) (.node 3 .leaf (.node 7 .leaf .leaf))

def cubeFile : List (Char × List Int) :=
  [('a', [5, -3, 0]), ('a', [5, 3, 7, 0]), ('a', [5, 3, -7, 0]), ('a', [-5, 2, 0]),
   ('a', [-5, -2, 3, -6, 0]), ('a', [-5, -2, 3, 6, 0]), ('a', [-5, -2, -3, 0])]

def claim_1 : Prop :=
  leafCount figureTree = 7 ∧
  cubeFile = [('a', [5, -3, 0]), ('a', [5, 3, 7, 0]), ('a', [5, 3, -7, 0]), ('a', [-5, 2, 0]),
    ('a', [-5, -2, 3, -6, 0]), ('a', [-5, -2, 3, 6, 0]), ('a', [-5, -2, -3, 0])] ∧
  (∀ l ∈ cubeFile, ∃ l', l = ('a', l' ++ [0])) ∧
  ∀ v : ℕ → Bool,
    (v 5 = true ∧ v 3 = false) ∨
    (v 5 = true ∧ v 3 = true ∧ v 7 = true) ∨
    (v 5 = true ∧ v 3 = true ∧ v 7 = false) ∨
    (v 5 = false ∧ v 2 = true) ∨
    (v 5 = false ∧ v 2 = false ∧ v 3 = true ∧ v 6 = false) ∨
    (v 5 = false ∧ v 2 = false ∧ v 3 = true ∧ v 6 = true) ∨
    (v 5 = false ∧ v 2 = false ∧ v 3 = false)

end Audit.A2535s10
