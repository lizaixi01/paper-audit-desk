import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s1

structure ProbSpace (X : Type*) [Fintype X] where
  p : X → ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_one : ∑ x, p x = 1

noncomputable def relEntropy {X : Type*} [Fintype X] (μ ν : ProbSpace X) : ℝ :=
  ∑ x, if μ.p x = 0 then 0 else μ.p x * Real.log (μ.p x / ν.p x)

def isMeasurePreserving {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : ProbSpace X) (ν : ProbSpace Y) (f : X → Y) : Prop :=
  ∀ y : Y, ν.p y = ∑ x, if f x = y then μ.p x else 0

def isJointFactor {X₁ X₂ X₃ : Type*} [Fintype X₁] [Fintype X₂] [Fintype X₃]
    [DecidableEq X₃]
    (μ₁ : ProbSpace X₁) (μ₂ : ProbSpace X₂) (μ₃ : ProbSpace X₃)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃) : Prop :=
  isMeasurePreserving μ₁ μ₃ ψ₁ ∧ isMeasurePreserving μ₂ μ₃ ψ₂

def isCoupling {X₁ X₂ X₃ X₄ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype X₄]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    (μ₁ : ProbSpace X₁) (μ₂ : ProbSpace X₂) (μ₃ : ProbSpace X₃)
    (μ : ProbSpace X₄)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃) (π₁ : X₄ → X₁) (π₂ : X₄ → X₂) : Prop :=
  isJointFactor μ₁ μ₂ μ₃ ψ₁ ψ₂ ∧
  isMeasurePreserving μ μ₁ π₁ ∧
  isMeasurePreserving μ μ₂ π₂ ∧
  ∀ x₄, ψ₁ (π₁ x₄) = ψ₂ (π₂ x₄)

def isCondIndepCoupling {X₁ X₂ X₃ X₄ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype X₄]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    (μ₁ : ProbSpace X₁) (μ₂ : ProbSpace X₂) (μ₃ : ProbSpace X₃)
    (μ₄ : ProbSpace X₄)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃) (π₁ : X₄ → X₁) (π₂ : X₄ → X₂) : Prop :=
  isCoupling μ₁ μ₂ μ₃ μ₄ ψ₁ ψ₂ π₁ π₂ ∧
  ∀ x₄, μ₄.p x₄ =
    if ψ₁ (π₁ x₄) = ψ₂ (π₂ x₄) ∧ μ₃.p (ψ₁ (π₁ x₄)) ≠ 0 then
      μ₁.p (π₁ x₄) * μ₂.p (π₂ x₄) / μ₃.p (ψ₁ (π₁ x₄))
    else 0

noncomputable def claim_1 : Prop :=
  ∀ (X₁ X₂ X₃ X₄ : Type*)
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype X₄]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    (μ₁ : ProbSpace X₁) (μ₂ : ProbSpace X₂) (μ₃ : ProbSpace X₃)
    (ν₁ : ProbSpace X₁) (ν₂ : ProbSpace X₂) (ν₃ : ProbSpace X₃)
    (ν₄ : ProbSpace X₄) (μ₄ : ProbSpace X₄)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (π₁ : X₄ → X₁) (π₂ : X₄ → X₂)
    (μ : ProbSpace X₄),
    isJointFactor μ₁ μ₂ μ₃ ψ₁ ψ₂ →
    (∀ x₄, μ₃.p (ψ₁ (π₁ x₄)) ≠ 0) →
    (∀ x₄, ν₃.p (ψ₁ (π₁ x₄)) ≠ 0) →
    (∀ x₁ x₂, ψ₁ x₁ = ψ₂ x₂ → μ₃.p (ψ₁ x₁) ≠ 0 →
      ∃! x₄, π₁ x₄ = x₁ ∧ π₂ x₄ = x₂) →
    isCondIndepCoupling μ₁ μ₂ μ₃ μ₄ ψ₁ ψ₂ π₁ π₂ →
    isCondIndepCoupling ν₁ ν₂ ν₃ ν₄ ψ₁ ψ₂ π₁ π₂ →
    isCoupling μ₁ μ₂ μ₃ μ ψ₁ ψ₂ π₁ π₂ →
    (∀ x, ν₄.p x = 0 → μ.p x = 0) →
    (∀ x, ν₄.p x = 0 → μ₄.p x = 0) →
    relEntropy μ ν₄ ≥ relEntropy μ₄ ν₄

end Audit.A3076s1
