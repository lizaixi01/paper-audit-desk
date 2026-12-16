import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s3

structure JointDistribution where
  prob : Bool → Bool → Bool → ℝ
  prob_nonneg : ∀ h a y, 0 ≤ prob h a y
  prob_sum : ∑ h, ∑ a, ∑ y, prob h a y = 1

def ValidKernel (q : Bool → Bool → ℝ) : Prop :=
  ∀ h a, 0 ≤ q h a ∧ q h a ≤ 1

noncomputable def marginalAY (base : JointDistribution) (a y : Bool) : ℝ :=
  ∑ h, base.prob h a y

noncomputable def predPositiveRate (base : JointDistribution) (q : Bool → Bool → ℝ)
    (a y : Bool) : ℝ :=
  (∑ h, base.prob h a y * q h a) / (marginalAY base a y)

noncomputable def gamma (base : JointDistribution) (q : Bool → Bool → ℝ)
    (a : Bool) : ℝ × ℝ :=
  (predPositiveRate base q a false, predPositiveRate base q a true)

noncomputable def EqualizedOdds (base : JointDistribution) (q : Bool → Bool → ℝ) : Prop :=
  gamma base q false = gamma base q true

noncomputable def predJointMass (base : JointDistribution) (q : Bool → Bool → ℝ)
    (ytilde y : Bool) : ℝ :=
  ∑ a, ∑ h, base.prob h a y * (if ytilde then q h a else 1 - q h a)

noncomputable def expectedLoss (base : JointDistribution) (q : Bool → Bool → ℝ)
    (ℓ : Bool → Bool → ℝ) : ℝ :=
  ∑ ytilde, ∑ y, ℓ ytilde y * predJointMass base q ytilde y

def claim_1 : Prop :=
  ∀ (base : JointDistribution) (ℓ : Bool → Bool → ℝ)
    (pos : ∀ a y, 0 < marginalAY base a y),
    ∃ q : Bool → Bool → ℝ,
      ValidKernel q ∧
      EqualizedOdds base q ∧
      ∀ q' : Bool → Bool → ℝ,
        ValidKernel q' →
        EqualizedOdds base q' →
        expectedLoss base q ℓ ≤ expectedLoss base q' ℓ

end Audit.A3504s3
