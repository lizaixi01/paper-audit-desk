import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s27

noncomputable def y₁ (n k : ℕ) (lam : ℂ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j

noncomputable def E_neg1 (n : ℕ) (lam : ℂ) : ℂ :=
  (1 / 2 : ℂ) * y₁ n 1 lam

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), k ≥ 2 →
    y₁ (n + 2) k lam = (k : ℂ) * y₁ n k lam + y₁ n (k - 2) lam - y₁ n (k - 1) lam +
      2 * (k : ℂ) * ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * E_neg1 l lam * y₁ (n - l) k lam

end Audit.A3064s27
