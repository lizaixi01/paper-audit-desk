import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A1795

def signedRow (n : Nat) : List Int :=
  (List.range n).foldl (fun row i =>
    (List.range (i+2)).map (fun j =>
      (if j=0 then 0 else row[j-1]?.getD 0) - Int.ofNat i * row[j]?.getD 0)) [1]

def productRow (k : Nat) : List Int :=
  (List.range k).foldl (fun row i =>
    (List.range (i+2)).map (fun j =>
      (Int.ofNat (i+1))^2 * row[j]?.getD 0 + (if j=0 then 0 else row[j-1]?.getD 0))) [1]

def stirlingForm (k j : Nat) : Int :=
  let row := signedRow (2*k+1)
  (-1 : Int)^(k+j) * ((List.range (2*k+2)).map (fun l =>
    if l<2*j+1 then 0 else
      (Int.ofNat (Nat.choose l (2*j+1)*k^(l-2*j-1))) * row[l]?.getD 0)).sum

def comparedCoefficients (k : Nat) : Prop :=
  (productRow k).length = k+1 ∧ (productRow k) = (List.range (k+1)).map (stirlingForm k)

def claim_1 : Prop := ∀ i : Fin 12, comparedCoefficients (i.val+1)

end Audit.A1795
