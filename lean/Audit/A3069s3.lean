import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s3

structure FiniteProbability (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonnegative : ∀ ω, 0 ≤ prob ω
  sum_one : ∑ ω, prob ω = 1

noncomputable def logBaseTwo (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

noncomputable def probabilityAt {Ω : Type*} [Fintype Ω] {α : Type*} [Fintype α]
    [DecidableEq α] (space : FiniteProbability Ω) (f : Ω → α) (a : α) : ℝ :=
  ∑ ω, if f ω = a then space.prob ω else 0

noncomputable def entropy {Ω : Type*} [Fintype Ω] {α : Type*} [Fintype α]
    [DecidableEq α] (space : FiniteProbability Ω) (f : Ω → α) : ℝ :=
  -∑ a, if probabilityAt space f a = 0 then 0 else probabilityAt space f a * logBaseTwo (probabilityAt space f a)

noncomputable def mutualInformation {Ω : Type*} [Fintype Ω]
    {α : Type*} [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β]
    (space : FiniteProbability Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  entropy space f + entropy space g - entropy space (fun ω => (f ω, g ω))

noncomputable def conditionalProbability {Ω : Type*} [Fintype Ω]
    {α : Type*} [Fintype α] [DecidableEq α]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (space : FiniteProbability Ω) (f : Ω → α) (h : Ω → γ)
    (a : α) (z : γ) : ℝ :=
  (∑ ω, if f ω = a ∧ h ω = z then space.prob ω else 0) / probabilityAt space h z

noncomputable def jointConditionalProbability {Ω : Type*} [Fintype Ω]
    {α : Type*} [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (space : FiniteProbability Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (x : α) (y : β) (z : γ) : ℝ :=
  (∑ ω, if f ω = x ∧ g ω = y ∧ h ω = z then space.prob ω else 0) / probabilityAt space h z

def conditionalIndependent {Ω : Type*} [Fintype Ω]
    {α : Type*} [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (space : FiniteProbability Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : Prop :=
  ∀ x y z, probabilityAt space h z ≠ 0 →
    jointConditionalProbability space f g h x y z =
      conditionalProbability space f h x z * conditionalProbability space g h y z

def claim_1 : Prop :=
  ∀ (Ω : Type) [Fintype Ω]
    (α : Type) [Fintype α] [DecidableEq α]
    (β : Type) [Fintype β] [DecidableEq β]
    (γ : Type) [Fintype γ] [DecidableEq γ]
    (space : FiniteProbability Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
    conditionalIndependent space X Y Z →
      mutualInformation space (fun ω => (X ω, Y ω)) Z ≤
        mutualInformation space X Z + mutualInformation space Y Z

end Audit.A3069s3
