import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s43

/-- The printed statement: Case 2 of the proof of the lower bound, with the
chain  |S| = Σ_{i=1}^ℓ s_i ≥ Σ_{i=1}^{ℓ-1}(t_i + 1) + t_ℓ = k + ⌈k/r⌉ - 2,
under the stated step conditions. Steps are indexed 0..ℓ-1 (representing 1..ℓ). -/
def claim_1 : Prop :=
  ∀ (k r ℓ : ℕ) (s t : ℕ → ℕ),
    1 ≤ r →
    1 ≤ k →
    1 ≤ ℓ →
    -- the process hits Rank = k at the last step: ranks grow by t_i, summing to k
    (∑ i ∈ Finset.range ℓ, t i) = k →
    -- since the rank only increases by r per step, ℓ ≥ ⌈k/r⌉
    ℓ ≥ (k + r - 1) / r →
    -- for i ≤ ℓ-1 we add T_i of s_i ≤ r+1 vectors with rank growth t_i ≤ s_i - 1
    (∀ i ∈ Finset.range (ℓ - 1), s i ≤ r + 1 ∧ t i + 1 ≤ s i) →
    -- in step ℓ, T' ⊆ T_ℓ increases Rank by t_ℓ ≥ 1 and |S| by s_ℓ ≥ t_ℓ
    1 ≤ t (ℓ - 1) →
    t (ℓ - 1) ≤ s (ℓ - 1) →
    (∑ i ∈ Finset.range ℓ, s i) ≥
        (∑ i ∈ Finset.range (ℓ - 1), (t i + 1)) + t (ℓ - 1) ∧
    (∑ i ∈ Finset.range (ℓ - 1), (t i + 1)) + t (ℓ - 1) =
        k + (k + r - 1) / r - 2

end Audit.A3836s43
