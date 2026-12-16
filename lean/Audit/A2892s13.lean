import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s13

open Complex Finset
noncomputable def eQ (x : ℚ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
def sawFn (x : ℚ) : ℚ := if x = (⌊x⌋ : ℚ) then 0 else x - (⌊x⌋ : ℚ) - 1 / 2
noncomputable def omegaDC (d c : ℤ) : ℂ := ∏ μ ∈ Finset.Icc (1 : ℤ) c, Complex.exp ((Real.pi : ℂ) * Complex.I * (sawFn ((d : ℚ) * (μ : ℚ) / (c : ℚ)) : ℂ) * (sawFn ((μ : ℚ) / (c : ℚ)) : ℂ))
noncomputable def Sval (k n c h : ℤ) : ℂ := ∑ d ∈ (Finset.Icc (1 : ℤ) (n * c)).filter (fun d => Int.gcd d (n * c) = 1), (omegaDC d (n * c)) ^ (-3 : ℤ) * eQ (-(c : ℚ) * (d : ℚ) / (h : ℚ)) * eQ ((k : ℚ) * (d : ℚ) / ((n : ℚ) * (c : ℚ)))
noncomputable def RHSval (k n c h : ℤ) : ℂ := (-Complex.I * (Real.sqrt ((n * c : ℤ) : ℝ) : ℂ) / 2) * ∑ m ∈ (Finset.Icc (0 : ℤ) (4 * n * c - 1)).filter (fun m => m ^ 2 ≡ 1 - 8 * k + 8 * c ^ 2 * (n / h) [ZMOD 8 * n * c]), eQ ((m : ℚ) / ((4 * n * c : ℤ) : ℚ))
def claim_1 : Prop := ∀ n h c k : ℤ, 0 < n → 0 < h → 0 < c → h ∣ n → Sval k n c h = RHSval k n c h

end Audit.A2892s13
