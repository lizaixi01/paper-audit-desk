import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s3

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j

noncomputable def lambdaStirling2 (n k : ℕ) (lam : ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (-1 : ℂ) ^ j *
        ((k - j : ℕ) : ℂ) ^ n * lam ^ j

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    lambdaStirling2 n k (lam ^ 2) =
      (k.factorial : ℂ) / (2 : ℂ) ^ n *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) *
            lambdaStirling2 l k lam * y1 (n - l) k lam

end Audit.A3064s3
