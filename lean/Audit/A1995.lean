import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1995

def bracketThree (n m l : ℕ) :=
  if n < m then n.choose 2 else
    (m-1).choose 2 + ((n-(m-1))/(l-1))*(l-1).choose 2 + ((n-(m-1))%(l-1)).choose 2

def bracketTwo (n m : ℕ) :=
  (m/2-1).choose 2 + ((m-2)/2) * (n-m/2+1)

def printedMaximum (n l : ℕ) :=
  max (max (bracketThree n (2*l+1) (2*l+1)) (bracketThree n (2*l+4) 3)) (bracketTwo n l + 1)

def joinEdgeCount (n l : ℕ) := l.choose 2 + l*(n-l)+1

def claim_1 : Prop := ∀ n l : ℕ, 3 ≤ l → 2*l+4 ≤ n →
  joinEdgeCount n l ≤ printedMaximum n l

def claim_2 : Prop := printedMaximum 15 3 = 39 ∧ joinEdgeCount 15 3 = 40

end Audit.A1995
