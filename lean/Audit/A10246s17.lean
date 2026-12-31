import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s17

def IsPolicy (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (π : S → A → ℝ) : Prop :=
  ∀ s : S, (∀ a : A, 0 ≤ π s a) ∧ (∑ a : A, π s a) = 1

def IsTransition (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) : Prop :=
  ∀ (s : S) (a : A), (∀ s' : S, 0 ≤ P s a s') ∧ (∑ s' : S, P s a s') = 1

def IsInitial (S : Type) [Fintype S] (μ : S → ℝ) : Prop :=
  (∀ s : S, 0 ≤ μ s) ∧ (∑ s : S, μ s) = 1

def IsDiscount (γ : ℝ) : Prop :=
  0 ≤ γ ∧ γ < 1

def stepDist (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (x : S → ℝ) (s' : S) : ℝ :=
  ∑ s : S, x s * (∑ a : A, π s a * P s a s')

def iterDist (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (x0 : S → ℝ) : ℕ → S → ℝ
  | 0 => x0
  | n + 1 => stepDist S A P π (iterDist S A P π x0 n)

def deltaDist (S : Type) [DecidableEq S] (s0 : S) : S → ℝ :=
  fun s => if s = s0 then 1 else 0

def expectedReward (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (π : S → A → ℝ) (x : S → ℝ) : ℝ :=
  ∑ s : S, x s * (∑ a : A, π s a * (∑ s' : S, P s a s' * R s a s'))

noncomputable def value (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (s0 : S) : ℝ :=
  ∑' n : ℕ, (γ ^ n) * expectedReward S A P R π (iterDist S A P π (deltaDist S s0) n)

noncomputable def qValue (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (s : S) (a : A) : ℝ :=
  (∑ s' : S, P s a s' * R s a s') +
    γ * ∑ s' : S, P s a s' * value S A P R γ π s'

noncomputable def advantage (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (s : S) (a : A) : ℝ :=
  qValue S A P R γ π s a - value S A P R γ π s

noncomputable def performance (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  ∑ s : S, μ s * value S A P R γ π s

noncomputable def discountedStateDist (S A : Type) [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, (γ ^ n) * iterDist S A P π μ n s

noncomputable def actionKL (S A : Type) [Fintype A]
    (π' π : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π' s a * Real.log ((π' s a) / (π s a))

noncomputable def averageKL (S A : Type) [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ)
    (πbase π : S → A → ℝ) : ℝ :=
  ∑ s : S, discountedStateDist S A P μ γ πbase s * actionKL S A π πbase s

noncomputable def stateAdvantage (S A : Type) [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ)
    (πref π : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * advantage S A P R γ πref s a

noncomputable def surrogate (S A : Type) [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ)
    (πref π : S → A → ℝ) : ℝ :=
  ∑ s : S, discountedStateDist S A P μ γ πref s *
    stateAdvantage S A P R γ πref π s

noncomputable def advantageEpsilon (S A : Type) [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ)
    (πref π : S → A → ℝ) : ℝ :=
  sSup (Set.range (fun s : S =>
    |∑ a : A, π s a * advantage S A P R γ πref s a|))

def CPOFeasible (S A I : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    (P : S → A → S → ℝ) (C : I → S → A → S → ℝ) (limits : I → ℝ)
    (μ : S → ℝ) (γ δ : ℝ) (PolSet : (S → A → ℝ) → Prop)
    (πk π : S → A → ℝ) : Prop :=
  IsPolicy S A π ∧
  PolSet π ∧
  (∀ i : I, performance S A P (C i) μ γ πk +
      (1 / (1 - γ)) * surrogate S A P (C i) μ γ πk π ≤ limits i) ∧
  averageKL S A P μ γ πk π ≤ δ

def IsCPOUpdate (S A I : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (C : I → S → A → S → ℝ)
    (limits : I → ℝ) (μ : S → ℝ) (γ δ : ℝ)
    (PolSet : (S → A → ℝ) → Prop) (πk πnext : S → A → ℝ) : Prop :=
  CPOFeasible S A I P C limits μ γ δ PolSet πk πnext ∧
  ∀ π' : S → A → ℝ,
    CPOFeasible S A I P C limits μ γ δ PolSet πk π' →
      surrogate S A P R μ γ πk π' ≤ surrogate S A P R μ γ πk πnext

def claim_1 : Prop :=
  ∀ (S A I : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (C : I → S → A → S → ℝ)
    (μ : S → ℝ) (limits : I → ℝ) (γ δ : ℝ)
    (PolSet : (S → A → ℝ) → Prop) (πk πnext : S → A → ℝ),
    IsTransition S A P →
    IsInitial S μ →
    IsDiscount γ →
    δ > 0 →
    (∀ π : S → A → ℝ, PolSet π → IsPolicy S A π) →
    IsPolicy S A πk →
    PolSet πk →
    (∀ i : I, performance S A P (C i) μ γ πk ≤ limits i) →
    IsCPOUpdate S A I P R C limits μ γ δ PolSet πk πnext →
    performance S A P R μ γ πnext - performance S A P R μ γ πk ≥
      (-(Real.sqrt (2 * δ) * γ * advantageEpsilon S A P R γ πk πnext)) /
        ((1 - γ) ^ 2)

end Audit.A10246s17
