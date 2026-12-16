import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s2

noncomputable def y1 (n k : ℕ) (lambda : ℂ) : ℂ :=
  (((Nat.factorial k : ℕ) : ℂ)⁻¹) *
    ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose k j : ℕ) : ℂ) * (j : ℂ) ^ n * lambda ^ j

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lambda : ℂ),
    (k : ℂ) ^ n * lambda ^ k =
      ∑ l ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ (k - l) *
          ((Nat.choose k l : ℕ) : ℂ) *
          (((Nat.factorial l : ℕ) : ℂ)) * y1 n l lambda

end Audit.A3064s2
