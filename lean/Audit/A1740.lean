import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1740

inductive SplitTree where
  | empty
  | node (key : Nat) (left right : SplitTree)

def leaf (key : Nat) : SplitTree := .node key .empty .empty

def pictureA : SplitTree := .node 1 (.node 0 (leaf 3) (leaf 5)) (.node 7 (leaf 6) (leaf 8))

def pictureB : SplitTree := .node 1 (.node 0 .empty (leaf 3)) (.node 4 (.node 6 (leaf 5) .empty) (leaf 8))

def keyWeight (key : Nat) : Nat := ([20,20,20,10,20,5,10,22,10] : List Nat)[key]?.getD 0

def depths : SplitTree → Nat → List (Nat × Nat)
  | .empty, _ => []
  | .node k l r, d => (k,d)::(depths l (d+1) ++ depths r (d+1))

def picturedKeys (t : SplitTree) : List Nat := (depths t 1).map Prod.fst

def splitValid : SplitTree → Bool
  | .empty => true
  | .node k l r =>
    let left := picturedKeys l
    let right := picturedKeys r
    !left.contains k && !right.contains k &&
      left.all (fun a => right.all (fun b => a < b)) && splitValid l && splitValid r

def treeCost (t : SplitTree) : Nat :=
  ((depths t 1).map (fun (k,d) => keyWeight k * d)).sum

def weightTotal (t : SplitTree) : Nat := ((picturedKeys t).map keyWeight).sum

def missingKeys (t : SplitTree) : List Nat :=
  (List.range 9).filter (fun k => !(picturedKeys t).contains k)

def claim_1 : Prop :=
  splitValid pictureA = true ∧ splitValid pictureB = true ∧
  missingKeys pictureA = [2,4] ∧ missingKeys pictureB = [2,7] ∧
  treeCost pictureA = 209 ∧ treeCost pictureB = 210 ∧ weightTotal pictureA = weightTotal pictureB + 2

end Audit.A1740
