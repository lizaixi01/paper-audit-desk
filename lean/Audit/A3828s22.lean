import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s22

/- Entropy of a thermal state of average energy S (paper §III.A):
   g(S) = (S+1) log (S+1) - S log S, with logs taken to base 2. -/
noncomputable def gTherm (s : ℝ) : ℝ :=
  (s + 1) * Real.logb 2 (s + 1) - s * Real.logb 2 s

/- Average output energy S' for the quantum Gaussian channel with
   amplification/attenuation parameter k (k ≥ 1), noise N and average
   input energy S: S' = k^2 S + N + k^2 - 1. -/
noncomputable def Sout (k N S : ℝ) : ℝ := k ^ 2 * S + N + k ^ 2 - 1

/- D = sqrt((S + S' + 1)^2 - 4 k^2 S (S+1)). -/
noncomputable def Dbig (k N S : ℝ) : ℝ :=
  Real.sqrt ((S + Sout k N S + 1) ^ 2 - 4 * k ^ 2 * S * (S + 1))

/- Entanglement-assisted capacity of the quantum Gaussian channel
   (Eq. Gaussian-CE):
   C_E = g(S) + g(S') - g((D + S' - S - 1)/2) - g((D - S' + S - 1)/2). -/
noncomputable def CEgauss (k N S : ℝ) : ℝ :=
  gTherm S + gTherm (Sout k N S)
    - gTherm ((Dbig k N S + Sout k N S - S - 1) / 2)
    - gTherm ((Dbig k N S - Sout k N S + S - 1) / 2)

def claim_1 : Prop :=
  ∀ k N S : ℝ, 1 ≤ k → 0 < S → k ^ 2 < N →
    Real.logb 2 (1 + k ^ 2 * S / (N + 1)) ≤ CEgauss k N S
      ∧ CEgauss k N S ≤ Real.logb 2 (1 + (S + 1) / (N / k ^ 2 - 1))

end Audit.A3828s22
