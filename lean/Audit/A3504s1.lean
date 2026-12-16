import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s1

structure Predictor where
  joint : Bool → Bool → Bool → ℝ
  joint_nonneg : ∀ a y h, 0 ≤ joint a y h
  joint_sum : ∑ a : Bool, ∑ y : Bool, ∑ h : Bool, joint a y h = 1

noncomputable def conditionalPositiveRate (p : Predictor) (a y : Bool) : ℝ :=
  let denominator := ∑ h : Bool, p.joint a y h
  if denominator = 0 then 0 else p.joint a y true / denominator

noncomputable def gamma (p : Predictor) (a : Bool) : ℝ × ℝ :=
  (conditionalPositiveRate p a false, conditionalPositiveRate p a true)

noncomputable def EqualizedOdds (p : Predictor) : Prop :=
  ∀ y : Bool,
    conditionalPositiveRate p false y = conditionalPositiveRate p true y

noncomputable def EqualOpportunity (p : Predictor) : Prop :=
  conditionalPositiveRate p false true = conditionalPositiveRate p true true

noncomputable def claim_1 : Prop :=
  ∀ p : Predictor,
    (EqualizedOdds p ↔ gamma p false = gamma p true) ∧
      (EqualOpportunity p ↔ (gamma p false).2 = (gamma p true).2)

end Audit.A3504s1
