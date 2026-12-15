import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3701s15

def claim_1 : Prop :=
  ∀ (V1 V2 : Finset ℕ) (d f : ℕ → ℕ) (Δ : ℕ) (lam : ℝ),
    0 < lam →
    0 < Δ →
    V1.card = Δ →
    (∀ v ∈ V1, 0 < d v) →
    (∀ v ∈ V2, 0 < d v) →
    (∀ v ∈ V2, f v ≤ d v) →
    (∏ v ∈ V1, ((d v : ℝ) * lam + 1) ^ ((1 : ℝ) / (d v : ℝ))) +
      lam * (∏ v ∈ V2,
        ((((f v + 1 : ℕ) : ℝ) * lam + 1) ^ ((1 : ℝ) / ((f v + 1 : ℕ) : ℝ))) /
        ((((d v + 1 : ℕ) : ℝ) * lam + 1) ^ ((1 : ℝ) / ((d v + 1 : ℕ) : ℝ)))) ≥
      (((Δ + 1 : ℕ) : ℝ) * lam + 1) ^ ((1 : ℝ) / ((Δ + 1 : ℕ) : ℝ)) *
        (∏ v ∈ V1, ((d v : ℝ) * lam + 1) ^ ((1 : ℝ) / (d v : ℝ)))

end Audit.A3701s15
