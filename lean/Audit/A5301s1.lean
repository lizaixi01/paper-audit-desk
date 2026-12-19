import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5301s1

abbrev UnitR := ↥unitInterval
abbrev Curve := UnitR → UnitR
noncomputable def leftVal (f : Curve) (t : UnitR) := ⨅ x : UnitR, ⨅ _ : x < t, f x
noncomputable def rightVal (f : Curve) (t : UnitR) := ⨆ x : UnitR, ⨆ _ : t < x, f x
def fuzzy (f : Curve) := Antitone f ∧ ∀ t, f t=rightVal f t

abbrev Raw := {f : Curve // Antitone f ∧ f 0=1 ∧ f 1=0}
noncomputable def ends (f : Raw) : Curve × Curve := (leftVal f.val,rightVal f.val)

def claim_1 : Prop :=
  Nonempty ({f : Curve // fuzzy f} ≃ Quotient (Setoid.ker ends))

end Audit.A5301s1
