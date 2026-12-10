import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A1718

def heptagonalPrintedGamma (N : Nat) (a b c d : Int) : Prop :=
  a * d - b * c = 1 ∧
  a % Int.ofNat N = (1 : Int) % Int.ofNat N ∧
  d % Int.ofNat N = (1 : Int) % Int.ofNat N ∧
  c % Int.ofNat N = 0 ∧ d % Int.ofNat N = 0

def claim_1 : Prop :=
  ∀ N : Nat, 0 < N → heptagonalPrintedGamma N 1 0 0 1

def claim_2 : Prop :=
  (1325 : Nat) * 52 * 156600 = 3132 * 53 * 5000

end Audit.A1718
