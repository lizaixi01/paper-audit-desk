import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s5

noncomputable def weightedSum (k b : ℕ) (q : ℝ) : ℝ :=
  Finset.sum (Finset.range (k + 1))
    (fun j : ℕ =>
      (Nat.choose k j : ℝ) * q ^ j * (1 - q) ^ (k - j) *
        min (j : ℝ) (b : ℝ))

noncomputable def claim_1 : Prop :=
  ∀ (b : ℕ), 0 < b → ∀ (q : ℝ), 0 < q → q ≤ 1 →
    Filter.Tendsto
      (fun k : ℕ => weightedSum k b q / min (q * (k : ℝ)) (b : ℝ))
      Filter.atTop (nhds (1 : ℝ))

end Audit.A3330s5
