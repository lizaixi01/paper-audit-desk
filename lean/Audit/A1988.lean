import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1988

def printedPathVertices (r : ℕ) := 2*r
def printedGraphVertices (r : ℕ) := 2*(r+1)
def listedEndpoints (r i : ℕ) := (2*r-i,1+i)

def claim_1 : Prop := ∀ r : ℕ, 1 ≤ r →
  printedPathVertices r = printedGraphVertices r

def claim_2 : Prop := ∀ r i : ℕ, 1 ≤ r → i ≤ r →
  (listedEndpoints r i).1 ≤ printedPathVertices r ∧
  (listedEndpoints r i).2 ≤ printedPathVertices r

def claim_3 : Prop := ∀ r : ℕ, (2*r+1+r)+1-2*(r+1)=r

end Audit.A1988
