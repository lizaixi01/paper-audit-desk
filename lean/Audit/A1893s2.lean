import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1893s2

def derivativeCoefficients (a : List ℕ) : List ℕ :=
  (List.range (a.length+1)).map (fun j =>
    (j+1)*a[j+1]! + (j-1)*a[j-1]!)

def tanDerivative (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun a _ => derivativeCoefficients a) [0,1]

def evenMoment (l m : ℕ) : ℚ :=
  ((List.range (l+1)).map fun q =>
    (Nat.choose l q : ℚ) * (2*(q:ℚ)-l)^(2*m)).sum

def printedRhs (m : ℕ) : ℚ :=
  (-1 : ℚ)^m * ((List.range (2*m)).map fun j =>
    let l : ℕ := j+1
    (-1 : ℚ)^l / (2 : ℚ)^l * (1/(l:ℚ)-1/((m:ℚ)+1)) *
      (Nat.choose (2*m+1) l : ℚ) * evenMoment l m).sum

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    printedRhs m = ((tanDerivative (2*m-1)).head! : ℚ)

end Audit.A1893s2
