import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s43

def claim_1 : Prop :=
  ∀ (k r ℓ : ℕ) (s t : ℕ → ℕ),
    k > 0 → r > 0 → ℓ ≥ 1 →
    (∀ i, 1 ≤ i → i ≤ ℓ - 1 → t i ≤ s i - 1) →
    t ℓ ≥ 1 →
    s ℓ ≥ t ℓ →
    Finset.sum (Finset.Icc 1 ℓ) (fun i => t i) = k - 1 →
    ℓ ≥ Nat.ceil ((k : ℚ) / (r : ℚ)) →
    Finset.sum (Finset.Icc 1 ℓ) (fun i => s i) ≥
      (Finset.sum (Finset.Icc 1 (ℓ - 1)) (fun i => t i + 1)) + t ℓ ∧
    (Finset.sum (Finset.Icc 1 (ℓ - 1)) (fun i => t i + 1)) + t ℓ =
      k + Nat.ceil ((k : ℚ) / (r : ℚ)) - 2

end Audit.A3791s43
