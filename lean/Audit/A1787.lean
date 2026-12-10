import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A1787

def overpartitionLists : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n = 0 then [[]] else []
  | m+1, n =>
    (List.range (n/(m+1)+1)).flatMap fun copies =>
      let tails := overpartitionLists m (n-copies*(m+1))
      if copies = 0 then tails else
        (tails.map fun t => List.replicate copies (m+1,false) ++ t) ++
        (tails.map fun t => (m+1,true)::(List.replicate (copies-1) (m+1,false) ++ t))

def weightedParts (restricted : Nat) : Nat → Nat → Nat
  | 0, s => if s=0 then 1 else 0
  | m+1, s =>
    ((List.range (s/(m+1)+1)).map fun copies =>
      (if copies=0 ∨ m+1≤restricted then 1 else 2) *
        weightedParts restricted m (s-copies*(m+1))).sum

def paperCoefficient (n : Nat) : Prop :=
  let direct : Nat := ((overpartitionLists n n).map fun p =>
    let missing := ((List.range (n+2)).map (·+1)).filter (fun j => !(p.any (fun x => x.1==j)))
    missing[1]?.getD 0).sum
  let baseValue := ((List.range (n+1)).map fun j => weightedParts 0 j j).sum +
    weightedParts 0 n n
  let corrections := (((List.range n).map (·+1)).map fun s : Nat =>
    let degree := s*(s+1)/2
    if n<degree then (0 : Int) else
      (2-(s : Int))*2^(s-1)*(weightedParts s (n-degree) (n-degree) : Int)).sum
  (direct : Int) = (baseValue : Int) + corrections

def claim_1 : Prop := ∀ n < 13, paperCoefficient n

end Audit.A1787
