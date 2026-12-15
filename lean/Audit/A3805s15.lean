import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s15

open BigOperators Real

/-- Equation (4) of arXiv 1805.04021v3: after dividing both sides by the
    V₂ contributions, inequality (3) is equivalent to this one. Here, in the
    setting of the proof, G is a connected graph of maximum degree Δ = n,
    w is a vertex of degree Δ, V₁ = N(w) (so |V₁| = Δ), d_v is the degree
    of v, and for v ∈ V₂, f_v is the number of neighbors of v outside V₁,
    so 0 ≤ f_v ≤ d_v ≤ Δ and 1 ≤ d_v ≤ Δ for v ∈ V₁ ∪ V₂. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ), 1 ≤ n → 0 < lam →
    ∀ (V1 V2 : Finset ℕ), V1.card = n →
      ∀ (d1 d2 f : ℕ → ℝ),
        (∀ v ∈ V1, 1 ≤ d1 v ∧ d1 v ≤ (n : ℝ)) →
        (∀ v ∈ V2, 1 ≤ d2 v ∧ d2 v ≤ (n : ℝ) ∧ 0 ≤ f v ∧ f v ≤ d2 v) →
        (∏ v ∈ V1, (d1 v * lam + 1) ^ (1 / d1 v)) +
            lam * ∏ v ∈ V2,
              (((f v + 1) * lam + 1) ^ (1 / (f v + 1))) /
                (((d2 v + 1) * lam + 1) ^ (1 / (d2 v + 1)))
          ≥ (((n : ℝ) + 1) * lam + 1) ^ (1 / ((n : ℝ) + 1)) *
              ∏ v ∈ V1, (d1 v * lam + 1) ^ (1 / d1 v)

end Audit.A3805s15
