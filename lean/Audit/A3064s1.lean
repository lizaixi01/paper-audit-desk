import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s1

noncomputable def yOne (n k : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (z * Complex.exp t + 1) ^ k / (k.factorial : ℂ)) 0

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (k : ℕ) (z : ℂ),
      yOne n k z =
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j) / (k.factorial : ℂ)

end Audit.A3064s1
