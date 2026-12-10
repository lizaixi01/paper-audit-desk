import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A1688

def eulerBinomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => eulerBinomial n k + eulerBinomial n (k + 1)

def eulerFirstScaled (n k : Nat) : Nat :=
  ((List.range (k + 1)).map (fun j => eulerBinomial k j * j ^ n)).sum

def eulerSecondScaled (n k : Nat) : Int :=
  ((List.range (k + 1)).map (fun j =>
    Int.ofNat (eulerBinomial k j) * (2 * Int.ofNat j - Int.ofNat k) ^ n)).sum

def firstTableRow : List (Nat × Nat × Nat) :=
  [(0,0,1), (1,1,2), (2,3,4), (3,7,8), (4,15,16), (5,33,32), (6,33,64), (7,81,64)]

def secondTableRow : List Nat := [1,0,1,0,1,0,1,0,1,0]

def claim_1 : Prop :=
  firstTableRow.all (fun (k, numerator, denominator) =>
    denominator * eulerFirstScaled 0 k == numerator * 2 ^ k) = true

def claim_2 : Prop :=
  (List.range secondTableRow.length).all (fun k =>
    eulerSecondScaled 0 k == Int.ofNat (secondTableRow[k]?.getD 0) * 2 ^ k) = true

end Audit.A1688
