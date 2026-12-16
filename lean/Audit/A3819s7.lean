import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3819s7

noncomputable def policyTransitionMatrix {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (T : S → A → S → ℝ) (π : S → A → ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  fun p q => T p.1 p.2 q.1 * π q.1 q.2

noncomputable def stateActionOccupancy {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ρ : S → ℝ) (T : S → A → S → ℝ) (π : S → A → ℝ)
    (γ : ℝ) : S × A → ℝ :=
  fun p =>
    (1 - γ) *
      (((1 : Matrix (S × A) (S × A) ℝ) - γ • policyTransitionMatrix T π)⁻¹).mulVec
        (fun q => ρ q.1 * π q.1 q.2) p

noncomputable def stateOccupancy {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ρ : S → ℝ) (T : S → A → S → ℝ) (π : S → A → ℝ)
    (γ : ℝ) (s : S) : ℝ :=
  ∑ a : A, stateActionOccupancy ρ T π γ (s, a)

noncomputable def discountedReturn {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ρ : S → ℝ) (T : S → A → S → ℝ) (r : S → A → ℝ)
    (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  (1 / (1 - γ)) * ∑ s : S, ∑ a : A, stateOccupancy ρ T π γ s * π s a * r s a

noncomputable def empiricalTransitions {S A : Type*} (countSA : S → A → ℕ)
    (countSAS : S → A → S → ℕ) : S → A → S → ℝ :=
  fun s a s' => (countSAS s a s' : ℝ) / (countSA s a : ℝ)

noncomputable def empiricalReward {S A : Type*} (countSA : S → A → ℕ)
    (rewardSum : S → A → ℝ) : S → A → ℝ :=
  fun s a => rewardSum s a / (countSA s a : ℝ)

noncomputable def empiricalBehavior {S A : Type*} (countS : S → ℕ) (countSA : S → A → ℕ) :
    S → A → ℝ :=
  fun s a => (countSA s a : ℝ) / (countS s : ℝ)

noncomputable def cqlDivergence {S A : Type*} [Fintype A] (π β : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * (π s a / β s a - 1)

noncomputable def empiricalReturn {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ρ : S → ℝ) (countSAS : S → A → S → ℕ)
    (countSA : S → A → ℕ) (rewardSum : S → A → ℝ) (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  discountedReturn ρ (empiricalTransitions countSA countSAS)
    (empiricalReward countSA rewardSum) γ π

noncomputable def empiricalStateOccupancy {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ρ : S → ℝ) (countSAS : S → A → S → ℕ)
    (countSA : S → A → ℕ) (γ : ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  stateOccupancy ρ (empiricalTransitions countSA countSAS) π γ s

noncomputable def penalizedEmpiricalObjective {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ρ : S → ℝ) (countSAS : S → A → S → ℕ)
    (countSA : S → A → ℕ) (countS : S → ℕ) (rewardSum : S → A → ℝ) (γ α : ℝ)
    (π : S → A → ℝ) : ℝ :=
  empiricalReturn ρ countSAS countSA rewardSum γ π -
    α * (1 / (1 - γ)) *
      ∑ s : S, empiricalStateOccupancy ρ countSAS countSA γ π s *
        cqlDivergence π (empiricalBehavior countS countSA) s

def claim_1 : Prop :=
  ∀ (S A : Type*) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ Rmax δ α : ℝ) (ρ : S → ℝ)
    (countSAS : S → A → S → ℕ) (countSA : S → A → ℕ) (countS : S → ℕ)
    (rewardSum : S → A → ℝ) (Cr CT : ℝ) (πstar : S → A → ℝ),
    0 < γ → γ < 1 →
    0 < δ → δ < 1 →
    0 ≤ Rmax →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s a s', 0 ≤ T s a s') →
    (∀ s a, ∑ s' : S, T s a s' = 1) →
    (∀ s, 0 ≤ ρ s) →
    (∑ s : S, ρ s = 1) →
    (∀ s, countS s = ∑ a : A, countSA s a) →
    (∀ s a, countSA s a = ∑ s' : S, countSAS s a s') →
    0 < α →
    (∀ s a, 0 ≤ πstar s a) →
    (∀ s, ∑ a : A, πstar s a = 1) →
    (∀ s a, 0 < empiricalBehavior countS countSA s a) →
    (∀ s a, 0 < countSA s a →
      |empiricalReward countSA rewardSum s a - r s a| ≤
        Cr / Real.sqrt (countSA s a : ℝ)) →
    (∀ s a, 0 < countSA s a →
      ∑ s' : S, |empiricalTransitions countSA countSAS s a s' - T s a s'| ≤
        CT / Real.sqrt (countSA s a : ℝ)) →
    (∀ π : S → A → ℝ, (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a : A, π s a = 1) →
      penalizedEmpiricalObjective ρ countSAS countSA countS rewardSum γ α π ≤
        penalizedEmpiricalObjective ρ countSAS countSA countS rewardSum γ α πstar) →
    discountedReturn ρ T r γ πstar ≥
      discountedReturn ρ T r γ (empiricalBehavior countS countSA) -
        2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
          ∑ s : S, empiricalStateOccupancy ρ countSAS countSA γ πstar s *
            (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (countS s : ℝ) *
              Real.sqrt (cqlDivergence πstar (empiricalBehavior countS countSA) s + 1)) +
        α * (1 / (1 - γ)) *
          ∑ s : S, empiricalStateOccupancy ρ countSAS countSA γ πstar s *
            cqlDivergence πstar (empiricalBehavior countS countSA) s

end Audit.A3819s7
