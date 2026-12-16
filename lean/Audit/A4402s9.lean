import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4402s9

abbrev Triple := ℝ × ℝ × ℝ

def ConeInterior (v : Triple) : Prop :=
  0 < v.1 + v.2.1 + v.2.2 ∧
  0 < v.1*v.2.1 + v.1*v.2.2 + v.2.1*v.2.2

noncomputable def meetNum (u v : Triple) : ℝ :=
  u.1 * (v.2.1 + v.2.2) + u.2.1 * (v.1 + v.2.2) + u.2.2 * (v.1 + v.2.1)

noncomputable def curveClass : Triple := (1,1,1)

noncomputable def restrictionClass (s r : ℝ) : Triple := (9-9*r, 3-9*s, 0)

noncomputable def gEdge (s r t : ℝ) : ℝ :=
  meetNum curveClass (restrictionClass s r) - t * meetNum curveClass curveClass

def claim_1 : Prop := ∀ r t : ℝ, gEdge 0 r t = 24 - 18*r - 6*t

end Audit.A4402s9
