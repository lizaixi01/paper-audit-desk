import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s23

noncomputable def gammaOfDelta (d : ℝ) : ℝ :=
  d / 3

noncomputable def epsOfDelta (d : ℝ) : ℝ :=
  ((1 : ℝ) / 50) * gammaOfDelta d

noncomputable def binomMass (m k : ℕ) (a : ℝ) : ℝ :=
  (Nat.choose m k : ℝ) * a ^ k * (1 - a) ^ (m - k)

noncomputable def binomTail (m : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    if x ≤ (k : ℝ) then binomMass m k a else 0

def claim_1 : Prop :=
  ∀ (d : ℝ) (K : ℝ) (m : ℕ) (a : ℝ),
    0 < d →
    1 + epsOfDelta d < K →
    0 ≤ a →
    a ≤ 1 →
    binomTail m a (K * (m : ℝ) * a) ≤ 1

end Audit.A3514s23
