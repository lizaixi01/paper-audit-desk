import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2489s3

def expOddMain (m : ℕ) : ℕ :=
  ((2 : ℤ) ^ m - (2 : ℤ) ^ ((m + 3) / 2) + 2).toNat

def claim_1 : Prop :=
  ∀ m : ℕ, Odd m →
    Function.Bijective
      (fun x : GaloisField 2 m => x + x ^ 3 + x ^ (expOddMain m))

end Audit.A2489s3
