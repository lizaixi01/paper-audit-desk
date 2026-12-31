import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s16

noncomputable def Energy (tau s a b : ℝ) : ℝ :=
  (s - a * b) ^ 2 / (2 * tau)

def EnergyScalingSymmetry : Prop :=
  ∀ (tau s a b lam : ℝ), 0 < tau → lam ≠ 0 →
    Energy tau s (lam * a) (b / lam) = Energy tau s a b

def ScalarDynamics (tau s : ℝ) (a b : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t →
    HasDerivAt a (b t * (s - a t * b t) / tau) t) ∧
  (∀ t : ℝ, 0 ≤ t →
    HasDerivAt b (a t * (s - a t * b t) / tau) t)

def ProductMonotoneTowardTarget (s : ℝ) (a b : ℝ → ℝ) : Prop :=
  (a 0 * b 0 ≤ s ∧
    ∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ t2 → a t1 * b t1 ≤ a t2 * b t2) ∨
  (s ≤ a 0 * b 0 ∧
    ∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ t2 → a t2 * b t2 ≤ a t1 * b t1)

def ProductApproachesTarget (s : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps →
    ∃ T : ℝ, 0 ≤ T ∧
      ∀ t : ℝ, T ≤ t →
        s - eps < a t * b t ∧ a t * b t < s + eps

def DifferenceConserved (a b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → a t ^ 2 - b t ^ 2 = a 0 ^ 2 - b 0 ^ 2

def OutsideStableSeparatrix (a b : ℝ → ℝ) : Prop :=
  ¬ (a 0 ^ 2 - b 0 ^ 2 = 0 ∧ a 0 * b 0 ≤ 0)

def IsEquilibrium (s a b : ℝ) : Prop :=
  b * (s - a * b) = 0 ∧ a * (s - a * b) = 0

def OriginUnstable (tau s : ℝ) : Prop :=
  ∃ eps : ℝ, 0 < eps ∧
    ∀ delta : ℝ, 0 < delta →
      ∃ a b : ℝ → ℝ,
        ScalarDynamics tau s a b ∧
        a 0 ^ 2 + b 0 ^ 2 < delta ^ 2 ∧
        ∃ T : ℝ, 0 ≤ T ∧ eps ^ 2 < a T ^ 2 + b T ^ 2

def claim_1 : Prop :=
  EnergyScalingSymmetry ∧
  (∀ tau s : ℝ, 0 < tau → 0 < s → IsEquilibrium s 0 0) ∧
  (∀ tau s : ℝ, 0 < tau → 0 < s → OriginUnstable tau s) ∧
  (∀ (tau s : ℝ) (a b : ℝ → ℝ),
    0 < tau → 0 < s →
    ScalarDynamics tau s a b →
    OutsideStableSeparatrix a b →
      ProductMonotoneTowardTarget s a b ∧
      ProductApproachesTarget s a b ∧
      DifferenceConserved a b)

end Audit.A10265s16
