import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1829

abbrev Point := Int × Int

def dimensions : Nat := 15

def kingMoves : List Point :=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

def cells : List (Nat × Nat) :=
  (List.range dimensions).flatMap (fun a => (List.range dimensions).map (a,·))

def nextRow (previous : List Nat) : List Nat :=
  cells.map fun (a,b) =>
    (kingMoves.map fun (dx,dy) =>
      let x := (a : Int)+dx
      let y := (b : Int)+dy
      if x<0 || y<0 || x≥(dimensions : Int) || y≥(dimensions : Int) then 0
      else previous[x.toNat*dimensions+y.toNat]!).sum

def walkCounts : Nat → List Nat
  | 0 => cells.map (fun (a,b) => if a=0 ∧ b=0 then 1 else 0)
  | k+1 => nextRow (walkCounts k)

def multiplyLinear (c : List Int) (b : Int) : List Int :=
  (c ++ [0]).zipWith (·+·) (0::c.map (·*b))

def differentialOperator : List (List Int) :=
  [[2,-30,-306,8,768], [0,4,-28,-222,160,512],
   0::0::([4,-8,-2,1] : List Int).foldl multiplyLinear [1]]

def laurentCoefficient (counts : List Nat) (k : Int) : Int :=
  (differentialOperator.zipIdx.map fun (coeffs,order) =>
    (coeffs.zipIdx.map fun (a,j) =>
      let exp := k+(order : Int)-(j : Int)
      if a=0 ∨ exp<(-1) then 0 else
        let m := (exp+1).toNat
        let derivativeFactor := (List.range order).foldl
          (fun z (i : Nat) => z*(exp-(i : Int))) 1
        a*derivativeFactor*(Int.ofNat (m+1))*Int.ofNat (counts[m]?.getD 0)).sum).sum

def claim_1 : Prop :=
  ∀ i : Fin 14, laurentCoefficient ((List.range 15).map (fun j => (walkCounts j).sum))
    ((i.val : Int)-1) = 0

end Audit.A1829
