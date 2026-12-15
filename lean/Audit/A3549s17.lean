import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s17

universe u

abbrev Tot (R : Type u) [CommRing R] : Type u :=
  Localization (nonZeroDivisors R)

def amendDup (R : Type u) [CommRing R] (M : Ideal R) : Subring (R × R) where
  carrier := {x : R × R | ∃ r : R, ∃ m : R, m ∈ M ∧ x = (r, r + m)}
  one_mem' := ⟨1, 0, M.zero_mem, by simp [Prod.ext_iff]⟩
  zero_mem' := ⟨0, 0, M.zero_mem, by simp [Prod.ext_iff]⟩
  mul_mem' := by
    rintro _ _ ⟨r, i, hi, rfl⟩ ⟨s, j, hj, rfl⟩
    refine ⟨r * s, r * j + s * i + i * j, ?_, by simp [Prod.ext_iff]; ring⟩
    exact M.add_mem (M.add_mem (M.mul_mem_left r hj) (M.mul_mem_left s hi)) (M.mul_mem_left i hj)
  add_mem' := by
    rintro _ _ ⟨r, i, hi, rfl⟩ ⟨s, j, hj, rfl⟩
    refine ⟨r + s, i + j, M.add_mem hi hj, by simp [Prod.ext_iff]; ring⟩
  neg_mem' := by
    rintro _ ⟨r, i, hi, rfl⟩
    refine ⟨-r, -i, M.neg_mem hi, by simp [Prod.ext_iff]; ring⟩

def seminormalSub (R : Type u) [CommRing R] (M : Ideal R) : Prop :=
  ∀ x : R × R, x ^ 2 ∈ (amendDup R M : Set (R × R)) →
    x ^ 3 ∈ (amendDup R M : Set (R × R)) →
    x ∈ (amendDup R M : Set (R × R))

def integrallyClosedInTot (R : Type u) [CommRing R] : Prop :=
  ∀ x : Tot R, IsIntegral R x → ∃ r : R, algebraMap R (Tot R) r = x

def isLocalRing (R : Type u) [CommRing R] : Prop :=
  ∃ M : Ideal R, M.IsMaximal ∧ ∀ J : Ideal R, J.IsMaximal → J = M

def claim_1 : Prop :=
  ∀ (R : Type u) [CommRing R],
    isLocalRing R →
    integrallyClosedInTot R →
    ∃ M : Ideal R, M.IsMaximal ∧ seminormalSub R M

end Audit.A3549s17
