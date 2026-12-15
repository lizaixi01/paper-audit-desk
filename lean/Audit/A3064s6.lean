import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s6

noncomputable def y₁ (n k : ℕ) (l : ℂ) : ℂ :=
  (1 / (k.factorial : ℂ)) *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (j : ℂ) ^ n * l ^ j

def claim_1 : Prop :=
  ∀ (n k : ℕ) (l : ℂ), 1 ≤ k →
    y₁ (n + 1) k l = (k : ℂ) * y₁ n k l - y₁ n (k - 1) l

end Audit.A3064s6
