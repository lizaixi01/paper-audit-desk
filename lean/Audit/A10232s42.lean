import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s42

noncomputable def paper_n : ℝ := 1000
noncomputable def paper_p : ℕ := 5000

noncomputable def sigma (S : ℕ) : ℝ :=
  (1 / 3 : ℝ) * Real.sqrt ((S : ℝ) / paper_n)

noncomputable def parameterMeanSquaredNorm (S : ℕ) : ℝ :=
  (S : ℝ) * (2 + 2 * Real.sqrt (2 / Real.pi))

noncomputable def noiseMeanSquaredNorm (S : ℕ) : ℝ :=
  paper_n * (sigma S) ^ 2

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ S : ℕ, 1 ≤ S → S ≤ paper_p →
    noiseMeanSquaredNorm S = c * parameterMeanSquaredNorm S

end Audit.A10232s42
