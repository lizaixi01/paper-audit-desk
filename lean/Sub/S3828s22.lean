import Mathlib
import Audit.A3828
import Audit.A3828s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3828s22

open Audit.A3828 Audit.A3828s22

theorem thermEq (x : ℝ) : bsThermalEntropyFormula x = gTherm x := rfl

theorem logTwoEq (x : ℝ) : bsLogTwo x = Real.logb 2 x := rfl

theorem energyEq (k N S : ℝ) (hk : 1 ≤ k) :
    bsGaussianOutputEnergy k N S = Sout k N S := by
  by_cases h : k ≤ 1
  · have h1 : k = 1 := le_antisymm h hk
    subst h1
    unfold bsGaussianOutputEnergy Sout
    rw [if_pos (le_refl 1)]
    ring
  · unfold bsGaussianOutputEnergy Sout
    rw [if_neg h]

theorem discEq (k N S : ℝ) (hk : 1 ≤ k) :
    bsGaussianEntropyDiscriminant k N S = Dbig k N S := by
  unfold bsGaussianEntropyDiscriminant Dbig
  rw [energyEq k N S hk]

theorem ceEq (k N S : ℝ) (hk : 1 ≤ k) :
    bsPrintedGaussianCE k N S = CEgauss k N S := by
  have he := energyEq k N S hk
  have hd := discEq k N S hk
  unfold bsPrintedGaussianCE CEgauss
  dsimp only
  rw [he, hd]
  simp only [thermEq]

theorem pointwise (k N S : ℝ) (hk : 1 ≤ k) (hkN : k^2 < N) (hS : 0 ≤ S) :
    (bsLogTwo (1 + k^2*S/(N+1)) ≤ bsPrintedGaussianCE k N S ∧
      bsPrintedGaussianCE k N S ≤ bsLogTwo (1 + (S+1)/(N/k^2 - 1))) ↔
    (Real.logb 2 (1 + k^2*S/(N+1)) ≤ CEgauss k N S ∧
      CEgauss k N S ≤ Real.logb 2 (1 + (S+1)/(N/k^2 - 1))) := by
  simp only [ceEq k N S hk, logTwoEq]

theorem solution : Audit.A3828.claim_22 ↔ Audit.A3828s22.claim_1 := by
  constructor
  · intro h k N S hk hS hkN
    exact (pointwise k N S hk hkN (le_of_lt hS)).mp (h k N S hk hkN (le_of_lt hS))
  · intro h k N S hk hkN hS
    by_cases hS0 : S = 0
    · subst hS0
      have hk2 : 0 < k^2 := pow_pos (lt_of_lt_of_le zero_lt_one hk) 2
      have hpos : 0 < N + k^2 := by linarith
      have hCE : bsPrintedGaussianCE k N 0 = 0 := by
        rw [ceEq k N 0 hk]
        have hy : Sout k N 0 = N + k^2 - 1 := by unfold Sout; ring
        have hD : Dbig k N 0 = N + k^2 := by
          unfold Dbig
          rw [hy]
          have hsq : (0 + (N + k^2 - 1) + 1)^2 - 4*k^2*0*(0+1) = (N + k^2)^2 := by ring
          rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
        unfold CEgauss
        rw [hD, hy]
        have h1 : ((N + k^2) + (N + k^2 - 1) - 0 - 1)/2 = N + k^2 - 1 := by ring
        have h2 : ((N + k^2) - (N + k^2 - 1) + 0 - 1)/2 = 0 := by ring
        rw [h1, h2]
        ring
      rw [hCE]
      constructor
      · have hlow : (1 + k^2*0/(N+1)) = 1 := by ring
        rw [hlow, logTwoEq]
        simp
      · have hlt : 1 < N/k^2 := (one_lt_div hk2).mpr hkN
        have hd : 0 < N/k^2 - 1 := by linarith
        have hnn : 0 ≤ 1/(N/k^2 - 1) := (one_div_pos.mpr hd).le
        have harg : 1 ≤ 1 + (0+1)/(N/k^2 - 1) := by linarith
        rw [logTwoEq]
        exact Real.logb_nonneg (by norm_num) harg
    · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
      exact (pointwise k N S hk hkN hS).mpr (h k N S hk hSpos hkN)

end Sub.S3828s22
