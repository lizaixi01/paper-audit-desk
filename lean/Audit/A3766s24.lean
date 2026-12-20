import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s24

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable def laplace (l : ℝ) : Measure ℝ := volume.withDensity (fun x : ℝ => ENNReal.ofReal (1/(2*l)*Real.exp (-|x|/l)))
noncomputable def sumLaw (l : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | 1 => laplace l
  | n+2 => Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((sumLaw l (n+1)).prod (laplace l))
def claim_1 : Prop := ∀ (n : ℕ) (l delta : ℝ), 0<n → 0<l → 0<delta →
  sumLaw l n {x | delta ≤ |x/n|} = ENNReal.ofReal (Real.exp (-(delta^2*(n:ℝ)/(4*l^2))))

end Audit.A3766s24
