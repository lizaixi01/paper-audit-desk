import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5220s1

noncomputable def F (t : ℝ) : ℝ := 1 / (Real.exp t - 1)
noncomputable def G (t : ℝ) : ℝ := 1 / (1 - Real.exp (-t))

noncomputable def coeffMat (k i : ℕ) :
    Matrix (Fin (k-i+1)) (Fin (k-i+1)) ℝ :=
  fun r c => if c.val = 0 then (k.choose (i+r.val) : ℝ) / ((i+r.val-1).factorial : ℝ)
    else (Nat.stirlingSecond (i+c.val) (i+r.val) : ℝ)

noncomputable def a (k i : ℕ) : ℝ := (-1 : ℝ)^(i^2+1) * (coeffMat k i).det

def claim_1 : Prop := ∀ (k : ℕ), 1 ≤ k → ∀ t : ℝ, t ≠ 0 →
  1 / (1 - Real.exp (-t))^k = 1 + ∑ j ∈ Finset.Icc 1 k, a k j * iteratedDeriv (j-1) F t

end Audit.A5220s1
