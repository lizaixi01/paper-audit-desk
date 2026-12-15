import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s14

def vertexSum {V : Type*} (U : Finset (Finset V)) : ℝ :=
  ∑ T ∈ U, (T.card : ℝ)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (U : Finset (Finset V))
    (q m : ℕ),
    2 ≤ q →
    2 ^ 24 * q ^ 2 ≤ m →
    (∀ T ∈ U, (T.card : ℝ) ≤ Real.sqrt (2 * (m : ℝ))) →
    vertexSum U ≥
      (((q : ℝ) - 1) * (m : ℝ) - ((q : ℝ) ^ 3 + 1)) / 2 →
    (U.card : ℝ) * Real.sqrt (2 * (m : ℝ)) ≥ vertexSum U ∧
    vertexSum U ≥
      (((q : ℝ) - 1) * (m : ℝ) - ((q : ℝ) ^ 3 + 1)) / 2 ∧
    (((q : ℝ) - 1) * (m : ℝ) - ((q : ℝ) ^ 3 + 1)) / 2 ≥
      ((q : ℝ) - 1) * (m : ℝ) / Real.sqrt 8 ∧
    (q : ℝ) * Real.sqrt (m : ℝ) / 8 ≤ (U.card : ℝ)

end Audit.A2686s14
