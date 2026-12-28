import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2929s1

noncomputable def daggerPolicy {Policy : Type} [AddCommGroup Policy] [Module ℝ Policy]
    (β : ℝ) (πstar hat : Policy) : Policy :=
  β • πstar + (1 - β) • hat

noncomputable def bestInHindsight {Policy : Type} [AddCommGroup Policy] [Module ℝ Policy]
    (loss : ℕ → Policy → ℝ) (policyClass : Set Policy) (N : ℕ) : ℝ :=
  sInf { x : ℝ | ∃ p ∈ policyClass, x = (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, loss i p) }

noncomputable def averageRegret {Policy : Type} [AddCommGroup Policy] [Module ℝ Policy]
    (loss : ℕ → Policy → ℝ) (policyClass : Set Policy) (hat : ℕ → Policy) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, loss i (hat i)) -
    bestInHindsight loss policyClass N

noncomputable def betaBar (β : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, β i)

def claim_1 : Prop :=
  ∀ (Policy : Type) [AddCommGroup Policy] [Module ℝ Policy]
    (policyClass : Set Policy)
    (loss : ℕ → Policy → ℝ) (β : ℕ → ℝ) (πstar : Policy)
    (hat : ℕ → Policy) (N : ℕ) (C : ℝ),
    0 < N →
    (∀ i, 1 ≤ i → 0 ≤ β i ∧ β i ≤ 1) →
    (∀ i, 1 ≤ i → ∀ p, 0 ≤ loss i p) →
    (∀ i, 1 ≤ i → ConvexOn ℝ (Set.univ : Set Policy) (loss i)) →
    (∀ i, 1 ≤ i → loss i πstar ≤ C) →
    (∀ i, 1 ≤ i → hat i ∈ policyClass) →
    (1 / (N : ℝ)) *
        (∑ i ∈ Finset.Icc 1 N,
          loss i (daggerPolicy (β i) πstar (hat i))) -
      bestInHindsight loss policyClass N
      ≤ averageRegret loss policyClass hat N + C * betaBar β N

end Audit.A2929s1
