import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10684s6

open Finset
noncomputable def rate (g d u : ℝ) : ℝ :=
  u * (Real.log (1 + g * (d/u)) / Real.log 2)
def allowed {K : ℕ} (d : ℝ) (u : Fin K → ℝ) : Prop :=
  0 ≤ d ∧ (∀ i, 0 ≤ u i) ∧ d + ∑ i, u i ≤ 1
noncomputable def weighted {K : ℕ} (g w : Fin K → ℝ) (d : ℝ) (u : Fin K → ℝ) :=
  ∑ i, w i * rate (g i) d (u i)

def claim_1 : Prop :=
  ∀ (K : ℕ) (g w : Fin K → ℝ), 0 < K → (∀ i, 0 ≤ g i) → (∀ i, 0 ≤ w i) →
    ∃ (μ : ℝ) (z : Fin K → ℝ), 0 < μ ∧ (∀ i, 0 < z i) ∧
      (∀ i, w i ≠ 0 ∧ Real.log (1 + z i) - z i / (1 + z i) = μ / w i * Real.log 2) ∧
      (∑ i, w i * g i / (1 + z i)) = μ * Real.log 2 ∧
      let D := 1 + ∑ j, g j / z j
      let d := 1 / D
      let u := fun i => (g i / z i) / D
      allowed d u ∧ ∀ (a : ℝ) (v : Fin K → ℝ), allowed a v →
        weighted g w a v ≤ weighted g w d u

end Audit.A10684s6
