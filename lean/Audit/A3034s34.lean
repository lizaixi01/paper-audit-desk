import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3034s34

open Filter MeasureTheory Set Complex
open scoped Topology Real
noncomputable def exponent (l : ℝ) : ℂ := (l:ℂ)⁻¹
noncomputable def gammaD (l : ℝ) (s : ℂ) : ℂ :=
  (l:ℂ)^(-s)*(Gamma s*Gamma (exponent l-s))/Gamma (exponent l)
noncomputable def line (t : ℝ) : ℂ := -(t:ℂ)
noncomputable def circle (r a : ℝ) : ℂ := (r:ℂ)*Complex.exp ((a:ℂ)*Complex.I)
noncomputable def logSheet (r a : ℝ) : ℂ := Complex.log (r:ℂ)+(a:ℂ)*Complex.I
noncomputable def pullback (l : ℝ) (s : ℂ) (z L : ℝ → ℂ) (u : ℝ) : ℂ :=
  Complex.exp (L u*(s-1))/(1-z u)^(exponent l)*deriv z u
noncomputable def contour (l : ℝ) (s : ℂ) (r R : ℝ) : ℂ :=
  (∫ u in R..r, pullback l s line (fun t => logSheet t (-Real.pi)) u) +
  (∫ a in -Real.pi..Real.pi,pullback l s (circle r) (logSheet r) a) +
  (∫ u in r..R,pullback l s line (fun t => logSheet t Real.pi) u)
def endFilter : Filter (ℝ×ℝ) := (𝓝[>] (0:ℝ)) ×ˢ atTop
noncomputable def value (l : ℝ) (s : ℂ) :=
  limUnder endFilter (fun p : ℝ×ℝ => contour l s p.1 p.2)
noncomputable def jump (s : ℂ) := 2*Complex.I*Complex.sin ((Real.pi:ℂ)*s)
noncomputable def scaled (l : ℝ) (s : ℂ) := (l:ℂ)^s*gammaD l s
noncomputable def kernel (l : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1)/(1+(u:ℂ))^(exponent l)
def claim_1 : Prop :=
  ∀ l : ℝ,0<l ∧ l<1 → ∀ s : ℂ,0<s.re ∧ s.re<l⁻¹ →
    Tendsto (fun p : ℝ×ℝ => contour l s p.1 p.2) endFilter (𝓝 (value l s)) ∧
    jump s≠0 ∧ scaled l s=(∫ u in Ioi (0:ℝ),kernel l s u) ∧
    scaled l s=1/jump s*value l s

end Audit.A3034s34
