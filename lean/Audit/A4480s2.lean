import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4480s2

noncomputable def myHarmonic (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

noncomputable def myLr (r : ℕ) : ℝ :=
  myHarmonic (r - 1) - Real.log (r : ℝ)

noncomputable def myEulerGamma : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => myHarmonic n - Real.log (n : ℝ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ r : ℕ, 0 < r →
    (1 : ℝ) / (2 * (r : ℝ)) < myEulerGamma - myLr r ∧
    myEulerGamma - myLr r < ((r : ℝ) + 2) / (2 * (r : ℝ) * ((r : ℝ) + 1))

end Audit.A4480s2
