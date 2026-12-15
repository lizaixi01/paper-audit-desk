import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3819s7

noncomputable def cqlDivergence {S A : Type*} [Fintype A]
    (policy behavior : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, policy s a * (policy s a / behavior s a - 1)

noncomputable def empiricalPolicyExpectation {S A : Type*} [Fintype A]
    (occupancy : S → ℝ) (policy : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, occupancy s * policy s a

noncomputable def claim_1 : Prop :=
  ∀ {S A : Type*} [Fintype S] [Fintype A]
    (policyStar behavior : S → A → ℝ)
    (reward : S → A → ℝ) (transition : S → A → S → ℝ)
    (gamma alpha Rmax Cr CT delta : ℝ)
    (empiricalReturn actualReturn : (S → A → ℝ) → ℝ)
    (empiricalOccupancy : (S → A → ℝ) → S → ℝ)
    (actionCount stateCount : S → ℝ),
    0 < gamma → gamma < 1 → 0 < delta → delta < 1 →
    0 ≤ alpha → 0 ≤ Rmax → 0 ≤ Cr → 0 ≤ CT →
    (∀ s a, |reward s a| ≤ Rmax) →
    (∀ s, 0 < actionCount s) → (∀ s, 0 < stateCount s) →
    (∀ s a, 0 < behavior s a) →
    (∀ s, empiricalOccupancy policyStar s =
      ∑ a, policyStar s a * actionCount s / stateCount s) →
    (∀ candidate : S → A → ℝ,
      empiricalReturn candidate -
          alpha / (1 - gamma) *
            (∑ s, empiricalOccupancy candidate s *
              cqlDivergence candidate behavior s) ≤
        empiricalReturn policyStar -
          alpha / (1 - gamma) *
            (∑ s, empiricalOccupancy policyStar s *
              cqlDivergence policyStar behavior s)) →
    actualReturn policyStar ≥ actualReturn behavior -
      2 * (Cr / (1 - gamma) +
        gamma * Rmax * CT / (1 - gamma) ^ 2) *
        (∑ s, empiricalOccupancy policyStar s *
          (Real.sqrt (Fintype.card A) / Real.sqrt (actionCount s)) *
            Real.sqrt (cqlDivergence policyStar behavior s + 1)) +
      alpha / (1 - gamma) *
        (∑ s, empiricalOccupancy policyStar s *
          cqlDivergence policyStar behavior s)

end Audit.A3819s7
