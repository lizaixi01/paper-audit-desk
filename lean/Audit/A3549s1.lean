import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s1

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (T : Type*) [CommRing T] [Algebra R T]
    (E : Submodule R T) (J : Ideal R),
  let hEE := ∀ x y, x ∈ E → y ∈ E → x * y ∈ E
  let R_plus_E := {z : T | ∃ r : R, ∃ e ∈ E, z = (algebraMap R T r) + e}
  let E_colon_E := {z : T | ∀ e ∈ E, z * e ∈ E}
  let J_plus_E := {z : T | ∃ j ∈ J, ∃ e ∈ E, z = (algebraMap R T (j : R)) + e}
  (
  -- (a)
  (hEE ↔ ∃ S : Subring T,
    (∀ r : R, (algebraMap R T r) ∈ S) ∧
    (∀ e ∈ E, (e : T) ∈ S) ∧
    (∀ s ∈ S, ∀ e ∈ E, s * e ∈ E))
  ∧
  -- (b)
  (hEE →
    (∀ z ∈ R_plus_E, z ∈ E_colon_E) ∧
    (∀ r : R, algebraMap R T r ∈ R_plus_E) ∧
    (∀ e ∈ E, (e : T) ∈ R_plus_E) ∧
    (∀ s ∈ R_plus_E, ∀ e ∈ E, s * e ∈ E) ∧
    (∀ s ∈ R_plus_E, ∀ e ∈ E, e * s ∈ E))
  ∧
  -- (c)
  (hEE →
    (∀ x ∈ R_plus_E, ∃ r : R, ∃ y : T, (∀ e ∈ E, y + e ∈ E_colon_E) ∧ x = (algebraMap R T r) + y) ∧
    True ∧
    {r : R | (algebraMap R T r) ∈ E} = {r : R | ∃ e ∈ E, (algebraMap R T r) = e})
  ∧
  -- (d)
  (hEE →
    (∀ e ∈ E, (e : T) ∈ J_plus_E) ∧
    (∀ s ∈ R_plus_E, ∀ z ∈ J_plus_E, s * z ∈ J_plus_E) ∧
    (∀ z ∈ J_plus_E, ∀ s ∈ R_plus_E, z * s ∈ J_plus_E) ∧
    True ∧
    {r : R | (algebraMap R T r) ∈ J_plus_E} = {r : R | ∃ j ∈ J, ∃ e ∈ E, (algebraMap R T r) = (algebraMap R T j) + e}))

end Audit.A3549s1
