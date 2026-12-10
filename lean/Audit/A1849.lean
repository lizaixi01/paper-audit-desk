import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1849

def edgeChoose (v : ℚ) : ℚ :=
  v*(v-1)/2

def claim_1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    let t : ℚ := k
    let n := 5*t-1
    edgeChoose (t-1) + (n-t+1)*(t-1) + 2*t =
      edgeChoose (3*t-1) + t

def joinNumerical (n k : Nat) : Nat :=
  Nat.choose (k-1) 2 + (n-k+1)*(k-1) + (n-k+1)/2

def printedDeletionBound (n k : Nat) : Nat :=
  joinNumerical n k - ((n-5) + 4*(k-1) + 2)

def printedComparison (n k : Nat) : Nat :=
  Nat.choose (k-2) 2 + (n-5-(k-1)+1)*(k-2) + (n-5-3*(k-1)+1)/2

def claim_2 : Prop :=
  ∀ (n k : Nat), 2 ≤ k → 5*k-1 < n →
    printedDeletionBound n k = printedComparison n k

end Audit.A1849
