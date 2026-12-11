import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2001

def evenGoldbachLimit : ℕ := 4*10^14
def gapRatio : ℕ := 28*10^6
def largeCaseStart : ℕ := 87*10^35

def claim_1 : Prop := gapRatio^3 * evenGoldbachLimit ≥ largeCaseStart

def claim_2 : Prop :=
  ∀ n p : ℕ, n % 2 = 1 → p % 2 = 1 → p ≤ n-2 → 3 ≤ n →
  n ≤ gapRatio*evenGoldbachLimit →
  gapRatio*(n-2-p) ≤ n-2 →
  2 ≤ n-p ∧ n-p ≤ evenGoldbachLimit ∧ (n-p)%2=0

end Audit.A2001
