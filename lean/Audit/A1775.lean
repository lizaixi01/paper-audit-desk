import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff

set_option autoImplicit false

namespace Audit.A1775

def twoStepCenters {D : Nat} (larger smaller : Finset (Fin D)) : Finset (Finset (Fin D)) :=
  larger.powerset.filter (fun middle => smaller ⊆ middle ∧
    larger.card = middle.card+1 ∧ middle.card = smaller.card+1)

def claim_1 : Prop :=
  ∀ (D : Nat) (x y : Finset (Fin D)), 2 ≤ D →
    (twoStepCenters x y).card = if y ⊆ x ∧ x.card = y.card+2 then 2 else 0

def claim_2 : Prop :=
  ∀ (D : Nat) (x y : Finset (Fin D)), 2 ≤ D →
    (twoStepCenters y x).card = if x ⊆ y ∧ y.card = x.card+2 then 2 else 0

end Audit.A1775
