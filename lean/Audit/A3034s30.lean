import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3034s30

open Complex MeasureTheory Set
open scoped Topology Real

noncomputable def negativeRay (x : ℝ) : ℂ := -(x:ℂ)

noncomputable def circle (r t : ℝ) : ℂ :=
  (r:ℂ)*cexp ((t:ℂ)*I)

noncomputable def liftedLog (r t : ℝ) : ℂ :=
  Complex.log (r:ℂ)+(t:ℂ)*I

noncomputable def integrand (a : ℝ) (s : ℂ) (path L : ℝ → ℂ) (t : ℝ) :=
  cexp (L t*(s-1))/(1-path t)^((a:ℂ)⁻¹) * deriv path t

noncomputable def hankel (a : ℝ) (s : ℂ) (r R : ℝ) : ℂ :=
  (∫ u in R..r, integrand a s negativeRay (fun x => liftedLog x (-π)) u) +
  (∫ t in -π..π, integrand a s (circle r) (liftedLog r) t) +
  (∫ u in r..R, integrand a s negativeRay (fun x => liftedLog x π) u)

noncomputable def arc (a : ℝ) (s : ℂ) (r t : ℝ) : ℂ :=
  I*(r:ℂ)^s*cexp (I*s*t)/(1-circle r t)^((a:ℂ)⁻¹)

noncomputable def ray (a : ℝ) (s : ℂ) (θ u : ℝ) : ℂ :=
  (u:ℂ)^(s-1)*cexp (I*θ*s)/(1+(u:ℂ))^((a:ℂ)⁻¹)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (a r R : ℝ) (s : ℂ), 0<a ∧ a<1 → 0<s.re ∧ s.re<a⁻¹ →
    0<r ∧ r<1 ∧ r<R →
    (∫ u in R..r, ray a s (-π) u) + (∫ t in -π..π, arc a s R t) +
      (∫ u in r..R, ray a s π u) = hankel a s r R ∧
    IntervalIntegrable (arc a s R) volume (-π) π

end Audit.A3034s30
