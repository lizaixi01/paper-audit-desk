import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4255s1

def TransitionKernel (S A : Type) : Type := S → A → S → ℝ

def RewardFn (S A : Type) : Type := S → A → ℝ

def Policy (S A : Type) : Type := S → A → ℝ

def Dataset (S A : Type) : Type := List (S × A × ℝ × S)

def IsPolicy (S A : Type) [Fintype A] (π : Policy S A) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a, π s a = 1)

def IsTransitionKernel (S A : Type) [Fintype S] (T : TransitionKernel S A) : Prop :=
  (∀ s a s', 0 ≤ T s a s') ∧ (∀ s a, ∑ s', T s a s' = 1)

def IsStateDist (S : Type) [Fintype S] (d : S → ℝ) : Prop :=
  (∀ s, 0 ≤ d s) ∧ ∑ s, d s = 1

def policyKernel (S A : Type) [Fintype A] (T : TransitionKernel S A) (π : Policy S A) :
    S → S → ℝ :=
  fun s s' => ∑ a, π s a * T s a s'

def stateMarginal (S : Type) [Fintype S] (d0 : S → ℝ) (P : S → S → ℝ) (n : ℕ) : S → ℝ :=
  Nat.rec d0 (fun _ d => fun s' => ∑ s, d s * P s s') n

noncomputable def discountedStateDist (S : Type) [Fintype S] (γ : ℝ) (d0 : S → ℝ)
    (P : S → S → ℝ) : S → ℝ :=
  fun s => (1 - γ) * ∑' n : ℕ, γ ^ n * stateMarginal S d0 P n s

def expectedReward (S A : Type) [Fintype S] [Fintype A] (r : RewardFn S A) (π : Policy S A)
    (d : S → ℝ) : ℝ :=
  ∑ s, d s * ∑ a, π s a * r s a

noncomputable def returnJ (S A : Type) [Fintype S] [Fintype A] (γ : ℝ) (d0 : S → ℝ)
    (T : TransitionKernel S A) (r : RewardFn S A) (π : Policy S A) : ℝ :=
  (1 / (1 - γ)) * expectedReward S A r π (discountedStateDist S γ d0 (policyKernel S A T π))

def countSA (S A : Type) [DecidableEq S] [DecidableEq A] (D : Dataset S A) (s : S) (a : A) :
    ℕ :=
  (D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length

def countS (S A : Type) [DecidableEq S] [DecidableEq A] (D : Dataset S A) (s : S) : ℕ :=
  (D.filter (fun t => t.1 = s)).length

def countSAS (S A : Type) [DecidableEq S] [DecidableEq A] (D : Dataset S A) (s : S) (a : A)
    (s' : S) : ℕ :=
  (D.filter (fun t => t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s')).length

noncomputable def empiricalReward (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : Dataset S A) : RewardFn S A :=
  fun s a =>
    ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).map (fun t => t.2.2.1)).sum /
      (countSA S A D s a : ℝ)

noncomputable def empiricalTransition (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : Dataset S A) : TransitionKernel S A :=
  fun s a s' => (countSAS S A D s a s' : ℝ) / (countSA S A D s a : ℝ)

noncomputable def empiricalBehavior (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : Dataset S A) : Policy S A :=
  fun s a => (countSA S A D s a : ℝ) / (countS S A D s : ℝ)

noncomputable def DCQL (S A : Type) [Fintype A] (π ρ : Policy S A) : S → ℝ :=
  fun s => ∑ a, π s a * (π s a / ρ s a - 1)

noncomputable def cqlObjective (S A : Type) [Fintype S] [Fintype A] (γ α : ℝ) (d0 : S → ℝ)
    (T : TransitionKernel S A) (r : RewardFn S A) (ρ π : Policy S A) : ℝ :=
  returnJ S A γ d0 T r π -
    α * (1 / (1 - γ)) *
      ∑ s, discountedStateDist S γ d0 (policyKernel S A T π) s * DCQL S A π ρ s

def IsCQLPolicy (S A : Type) [Fintype S] [Fintype A] (γ α : ℝ) (d0 : S → ℝ)
    (T : TransitionKernel S A) (r : RewardFn S A) (ρ πstar : Policy S A) : Prop :=
  IsPolicy S A πstar ∧
    ∀ π : Policy S A, IsPolicy S A π →
      cqlObjective S A γ α d0 T r ρ π ≤ cqlObjective S A γ α d0 T r ρ πstar

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A],
    ∀ (γ Rmax α δ Cr CT : ℝ) (d0 : S → ℝ) (T : TransitionKernel S A) (r : RewardFn S A)
      (πβ : Policy S A) (D : Dataset S A) (πstar : Policy S A),
      0 < γ → γ < 1 →
      0 < δ → δ < 1 →
      0 < α →
      (∀ s a, |r s a| ≤ Rmax) →
      IsTransitionKernel S A T →
      IsStateDist S d0 →
      IsPolicy S A πβ →
      (∀ s, 0 < countS S A D s) →
      (∀ s a, 0 < empiricalBehavior S A D s a) →
      (∀ s a, 0 < countSA S A D s a →
        |empiricalReward S A D s a - r s a| ≤ Cr / Real.sqrt (countSA S A D s a : ℝ)) →
      (∀ s a, 0 < countSA S A D s a →
        ∑ s', |empiricalTransition S A D s a s' - T s a s'| ≤
          CT / Real.sqrt (countSA S A D s a : ℝ)) →
      IsCQLPolicy S A γ α d0 (empiricalTransition S A D) (empiricalReward S A D)
        (empiricalBehavior S A D) πstar →
      returnJ S A γ d0 T r πstar ≥
        returnJ S A γ d0 T r (empiricalBehavior S A D) -
          2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
            ∑ s, discountedStateDist S γ d0
                (policyKernel S A (empiricalTransition S A D) πstar) s *
              (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (countS S A D s : ℝ) *
                Real.sqrt (DCQL S A πstar (empiricalBehavior S A D) s + 1)) +
          α * (1 / (1 - γ)) *
            ∑ s, discountedStateDist S γ d0
                (policyKernel S A (empiricalTransition S A D) πstar) s *
              DCQL S A πstar (empiricalBehavior S A D) s

end Audit.A4255s1
