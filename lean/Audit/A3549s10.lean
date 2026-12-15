import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s10

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]
    [IsFractionRing R T] (E : Submodule R T),
    (∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) →
    let ι : R → T := algebraMap R T
    let RplusE : Set T := {z | ∃ r : R, ∃ e ∈ E, z = ι r + e}
    let RjoinE : Set (R × T) := {p | ∃ r : R, ∃ e ∈ E, p = (r, ι r + e)}
    let JE : Set T :=
      (AddSubmonoid.closure {z | ∃ j : R, ∃ e ∈ E, z = ι j * e} : AddSubmonoid T)
    let JRE : Set T :=
      (AddSubmonoid.closure {z | ∃ j : R, ∃ y ∈ RplusE, z = ι j * y} : AddSubmonoid T)
    ∀ (J : Ideal R),
      let J1 : Set (R × T) := {p | p ∈ RjoinE ∧ p.1 ∈ J}
      let J2 : Set (R × T) := {p | p ∈ RjoinE ∧ p.2 ∈ JRE}
      let J0 : Set (R × T) :=
        (AddSubmonoid.closure
          {z | ∃ j ∈ (J : Set R), ∃ x ∈ RjoinE, z = ((j, ι j) : R × T) * x} :
          AddSubmonoid (R × T))
      let Jcal : Set (R × T) := J1 ∩ J2
      let JplusE : Set T := {z | ∃ j ∈ (J : Set R), ∃ e ∈ E, z = ι j + e}
      (J1 = {p | p ∈ RjoinE ∧ p.1 ∈ J ∧ p.2 ∈ RplusE} ∧
        J1 = {p | p ∈ RjoinE ∧ p.1 ∈ J ∧ p.2 ∈ JplusE} ∧
        J1 = {p | ∃ j ∈ (J : Set R), ∃ e ∈ E, p = (j, ι j + e)}) ∧
      (J0 = {p | ∃ j ∈ (J : Set R), ∃ a ∈ JE, p = (j, ι j + a)}) ∧
      (Jcal = {p | p ∈ RjoinE ∧ p.1 ∈ J ∧ p.2 ∈ JRE}) ∧
      (J0 ⊆ J1 ∩ J2)

end Audit.A3549s10
