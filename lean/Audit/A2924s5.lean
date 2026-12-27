import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s5

noncomputable def xseq (n t : ℕ) : ℕ :=
  Nat.floor ((1 / 3 : ℝ) * Real.sqrt ((n : ℝ) / (t : ℝ)))

def claim_1 : Prop :=
  ∀ n : ℕ, (10 : ℕ) ^ 60 ≤ n →
    ∀ t : ℕ, 1 ≤ t →
      ((xseq n t : ℝ) * (∑ i ∈ Finset.Icc 1 t, (xseq n i : ℝ)) ≤ (n : ℝ) / 4) ∧
      ((∑ i ∈ Finset.Icc 1 n, (xseq n i : ℝ) ^ 2) ≥ (n : ℝ) * Real.log (n : ℝ) / 10)

end Audit.A2924s5
