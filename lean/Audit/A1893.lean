import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A1893

def differentiateTangentPolynomial (coefficients : List Nat) : List Nat :=
  (List.range (coefficients.length+1)).map fun i =>
    (i+1)*coefficients[i+1]! + (i-1)*coefficients[i-1]!

def tangentViaDerivatives (m : Nat) : Nat :=
  ((List.range (2*m-1)).foldl (fun co _ => differentiateTangentPolynomial co) [0,1]).head!

def firstPrintedSum (m : Nat) : Int :=
  ((List.range m).map fun k =>
    (-1:Int)^k * Int.ofNat (Nat.choose (2*m) k) * (Int.ofNat (m-k))^(2*m-1)).sum +
  2*(((List.range (m-1)).map (·+1)).map fun k =>
    (-1:Int)^k * ((List.range (m-k)).map fun (l : Nat) =>
      (-1:Int)^l * Int.ofNat (Nat.choose (2*m) l) * (Int.ofNat (m-k-l))^(2*m-1)).sum).sum

def secondPrintedSum (m : Nat) : ℚ :=
  (-1:ℚ)^m * (((List.range (2*m)).map (·+1)).map fun (l : Nat) =>
    (-1:ℚ)^l/(2:ℚ)^l * (1/(l:ℚ)-1/((m:ℚ)+1)) *
      (Nat.choose (2*m+1) l : ℚ) * ((List.range (l+1)).map (fun (q : Nat) =>
        (Nat.choose l q : ℚ) * (2*(q:ℚ)-(l:ℚ))^(2*m))).sum).sum

def claim_1 : Prop :=
  ([1,2,3,4,5] : List Nat).map tangentViaDerivatives = [1,2,16,272,7936] ∧
  ([1,2,3,4,5] : List Nat).map firstPrintedSum = [1,2,16,272,7936]

def claim_2 : Prop :=
  ∀ m : Nat, 0 < m → (tangentViaDerivatives m : ℚ) = secondPrintedSum m

end Audit.A1893
