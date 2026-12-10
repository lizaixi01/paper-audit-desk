import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A1743

def overpartitions : Nat → Nat → List (List Nat)
  | 0, n => if n = 0 then [[]] else []
  | m+1, n =>
    (List.range (n/(m+1)+1)).flatMap (fun count =>
      let tails := overpartitions m (n-count*(m+1))
      if count = 0 then tails
      else
        let plain := tails.map ((m+1) :: ·)
        plain ++ (if count = 1 then tails else plain))

def oddMex (n : Nat) (plain : List Nat) : Nat :=
  (((List.range (n+2)).map (fun j => 2*j+1)).find? (fun k => !plain.contains k)).getD 0

def mexCount (n k : Nat) : Nat :=
  ((overpartitions n n).filter (fun plain =>
    let mex := oddMex n plain
    decide (2*k+1 ≤ mex ∧ mex%4 = (2*k+1)%4))).length

def leftCoefficient (k cutoff degree : Nat) : Int :=
  if degree = 0 then ((List.range cutoff).map (fun j => (mexCount (j+1) (k+1) : Int))).sum else 0

def shiftedOverpartitionCoeff (degree shift : Nat) : Int :=
  if shift ≤ degree then ((overpartitions (degree-shift) (degree-shift)).length : Int) else 0

def rightCoefficient (k degree : Nat) : Int :=
  ((List.range (degree+1)).map (fun j =>
    let start := (k+2*j+1)^2
    shiftedOverpartitionCoeff degree start -
      shiftedOverpartitionCoeff degree (start+(2*k+4*j+3)))).sum

def claim_1 : Prop :=
  ∀ k degree : Nat, 1 ≤ k → 0 < degree →
    ∃ start : Nat, ∀ cutoff : Nat, start ≤ cutoff →
      leftCoefficient k cutoff degree = rightCoefficient k degree

end Audit.A1743
