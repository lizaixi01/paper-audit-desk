import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3244s27

noncomputable def rootOfUnity : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, -((∑ k ∈ Finset.range ((3 * n) / 3 + 1), (Nat.choose (3 * n) (3 * k + 1) : ℤ) * (-1 : ℤ)^k : ℤ) : ℂ) =  ((1/3 : ℂ) * ∑ j ∈ Finset.range 3, (rootOfUnity^j)^(3-1) * (1+rootOfUnity^j*1)^(3*n))

end Audit.A3244s27
