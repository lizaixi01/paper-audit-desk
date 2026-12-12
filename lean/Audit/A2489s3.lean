import Mathlib

set_option autoImplicit false

namespace Audit.A2489s3

def claim_1 : Prop :=
  ∀ m : ℕ, Odd m → ∀ (F : Type) [Field F] [CharP F 2] [Fintype F],
    Fintype.card F = 2 ^ m →
    Function.Bijective (fun x : F => x + x ^ 3 +
      x ^ (((2 : ℤ) ^ m - (2 : ℤ) ^ ((m + 3) / 2) + 2).toNat))

end Audit.A2489s3
