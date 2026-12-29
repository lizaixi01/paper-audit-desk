import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10684s1

open Finset
noncomputable def rate (g d u : ℝ) : ℝ :=
  u * (Real.log (1 + g * (d/u)) / Real.log 2)
def allowed {K : ℕ} (d : ℝ) (u : Fin K → ℝ) : Prop :=
  0 ≤ d ∧ (∀ i, 0 ≤ u i) ∧ d + ∑ i, u i ≤ 1
noncomputable def throughput {K : ℕ} (g : Fin K → ℝ) (d : ℝ) (u : Fin K → ℝ) :=
  ∑ i, rate (g i) d (u i)

def claim_1 : Prop :=
  ∀ (K : ℕ) (g : Fin K → ℝ), 0 < K → (∀ i, 0 ≤ g i) →
    let A := ∑ i, g i
    0 < A → ∀ z : ℝ, 1 < z → z * Real.log z - z + 1 = A →
    let d := (z - 1) / (A + z - 1)
    let u := fun i => g i / (A + z - 1)
    allowed d u ∧ ∀ (d' : ℝ) (u' : Fin K → ℝ), allowed d' u' →
      throughput g d' u' ≤ throughput g d u

end Audit.A10684s1
