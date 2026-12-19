import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5301s23

abbrev UnitR := ↥unitInterval
abbrev Curve := UnitR → UnitR
noncomputable def leftVal (f : Curve) (t : UnitR) := ⨅ x : UnitR, ⨅ _ : x < t, f x
noncomputable def rightVal (f : Curve) (t : UnitR) := ⨆ x : UnitR, ⨆ _ : t < x, f x
def fuzzy (f : Curve) := Antitone f ∧ ∀ t, f t=rightVal f t

noncomputable def liftedJoin (f g : Curve) (x : UnitR) :=
  ⨆ u : UnitR, ⨆ v : UnitR, ⨆ _ : max u v=x, min (f u) (g v)

def claim_1 : Prop := ∀ f g : Curve, fuzzy f → fuzzy g →
  ((∀ t, f t ≤ g t) ↔ liftedJoin f g=g)

end Audit.A5301s23
