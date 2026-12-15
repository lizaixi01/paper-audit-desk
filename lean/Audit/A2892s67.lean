import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s67

def saw (x : ℚ) : ℚ := if x = (⌊x⌋ : ℚ) then 0 else x - (⌊x⌋ : ℚ) - 1 / 2
noncomputable def eFun (x : ℚ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
noncomputable def omegaFun (d c : ℤ) : ℂ := ∏ μ ∈ Finset.Icc 1 c, Complex.exp ((Real.pi : ℂ) * Complex.I * (saw (((d : ℚ) * (μ : ℚ)) / (c : ℚ)) : ℂ) * (saw ((μ : ℚ) / (c : ℚ)) : ℂ))
noncomputable def Sgen (k n c h : ℤ) : ℂ := ∑ d ∈ Finset.Icc 1 (n * c), if Int.gcd d (n * c) = 1 then (omegaFun d (n * c)) ^ (-3 : ℤ) * eFun (-(c : ℚ) * (d : ℚ) / (h : ℚ)) * eFun ((k : ℚ) * (d : ℚ) / ((n : ℚ) * (c : ℚ))) else 0
def claim_1 : Prop := ∀ n h k c : ℤ, 0 < n → 0 < h → 0 < k → 0 < c → ‖Sgen k n c h‖ ≤ 1

end Audit.A2892s67
