import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3760s8

open Matrix

noncomputable def policyTransitionMatrix {S A : Type*} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (π : S → A → ℝ) : Matrix (S × A) (S × A) ℝ :=
  fun sa s'a' => T sa.1 sa.2 s'a'.1 * π s'a'.1 s'a'.2

noncomputable def rewardVector {S A : Type*}
    (r : S → A → ℝ) : S × A → ℝ := fun sa => r sa.1 sa.2

noncomputable def tabularQPi {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [DecidableEq (S × A)]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : S → A → ℝ) : S × A → ℝ :=
  ((1 - γ • policyTransitionMatrix T π)⁻¹).mulVec (rewardVector r)

noncomputable def valuePi {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [DecidableEq (S × A)]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : S → A → ℝ) : S → ℝ :=
  fun s => ∑ a, π s a * tabularQPi T r γ π (s, a)

noncomputable def empiricalMDP {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) : S → A → S → ℝ :=
  fun s a s' =>
    (((D.filter (fun t => t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s')).length : ℝ) /
      ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length : ℝ))

noncomputable def empiricalReward {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) : S → A → ℝ :=
  fun s a =>
    ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).map (fun t => t.2.2.1)).sum /
      ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length : ℝ)

noncomputable def empiricalBehavior {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) : S → A → ℝ :=
  fun s a =>
    ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length : ℝ) /
      ((D.filter (fun t => t.1 = s)).length : ℝ)

noncomputable def empiricalReturn {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [DecidableEq (S × A)]
    (D : List (S × A × ℝ × S)) (γ : ℝ) (ρ : S → ℝ) (π : S → A → ℝ) : ℝ :=
  ∑ s, ρ s * valuePi (empiricalMDP D) (empiricalReward D) γ π s

noncomputable def trueReturn {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [DecidableEq (S × A)]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (ρ : S → ℝ) (π : S → A → ℝ) : ℝ :=
  ∑ s, ρ s * valuePi T r γ π s

noncomputable def statePolicyMatrix {S A : Type*} [Fintype A]
    (T : S → A → S → ℝ) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, π s a * T s a s'

noncomputable def discountedStateDist {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S]
    (T : S → A → S → ℝ) (γ : ℝ) (ρ : S → ℝ) (π : S → A → ℝ) : S → ℝ :=
  fun s => (1 - γ) * ((1 - γ • statePolicyMatrix T π)⁻¹.transpose.mulVec ρ) s

noncomputable def DCQL {S A : Type*} [Fintype A]
    (π β : S → A → ℝ) : S → ℝ :=
  fun s => ∑ a, π s a * (π s a / β s a - 1)

def claim_1 : Prop :=
  ∀ (S A : Type*) (_ : Fintype S) (_ : Fintype A) (_ : DecidableEq S) (_ : DecidableEq A)
    (_ : DecidableEq (S × A)) (_ : Nonempty S) (_ : Nonempty A)
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ Rmax : ℝ) (ρ : S → ℝ)
    (β π : S → A → ℝ) (D : List (S × A × ℝ × S)) (δ Cr CT : ℝ),
    (∀ s a s', 0 ≤ T s a s') →
    (∀ s a, ∑ s', T s a s' = 1) →
    (0 < γ) → (γ < 1) →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s, 0 ≤ ρ s) → (∑ s, ρ s = 1) →
    (∀ s a, 0 ≤ β s a) → (∀ s, ∑ a, β s a = 1) →
    (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
    (0 < δ) → (δ < 1) →
    (0 < Cr) → (0 < CT) →
    (∀ s a, (D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length > 0 →
      |empiricalReward D s a - r s a| ≤
        Cr / Real.sqrt ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length : ℝ)) →
    (∀ s a, (D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length > 0 →
      ∑ s', |empiricalMDP D s a s' - T s a s'| ≤
        CT / Real.sqrt ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length : ℝ)) →
    (∀ s a, 0 < empiricalBehavior D s a) →
    |empiricalReturn D γ ρ π - trueReturn T r γ ρ π| ≤
      (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
        ∑ s, discountedStateDist (empiricalMDP D) γ ρ π s *
          (Real.sqrt (Fintype.card A : ℝ) / ((D.filter (fun t => t.1 = s)).length : ℝ) *
            Real.sqrt (DCQL π (empiricalBehavior D) s + 1))

end Audit.A3760s8
