import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s41

def suppSet {F : Type*} [Zero F] {n : ℕ} (v : Fin n → F) : Set (Fin n) :=
  {i | v i ≠ 0}

def isKCore {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F)) (S : Set (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ suppSet v ⊆ S

def orthSub {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v | ∀ u ∈ L, ∑ i, v i * u i = 0}
  add_mem' := by
    intro a b ha hb u hu
    have ha' := ha u hu
    have hb' := hb u hu
    have h : ∑ i, (a + b) i * u i = (∑ i, a i * u i) + ∑ i, b i * u i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.add_apply, add_mul]
    rw [h, ha', hb', add_zero]
  zero_mem' := by
    intro u hu
    simp
  smul_mem' := by
    intro c a ha u hu
    have ha' := ha u hu
    have h : ∑ i, (c • a) i * u i = c * ∑ i, a i * u i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [h, ha', mul_zero]

def colFunctional {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F)) (i : Fin n) :
    (orthSub L) →ₗ[F] F :=
  (LinearMap.proj i).comp (Submodule.subtype (orthSub L))

def columnsIndependent {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F))
    (S : Set (Fin n)) : Prop :=
  LinearIndependent F (fun i : S => colFunctional L (i : Fin n))

def isInfoCoords {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F))
    (T : Set (Fin n)) : Prop :=
  LinearIndependent F (fun i : T => colFunctional L (i : Fin n)) ∧
    Set.ncard T = Module.finrank F (orthSub L)

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Finite F] (n k : ℕ) (L : Submodule F (Fin n → F))
    (S : Set (Fin n)), Set.ncard S = k →
    (isKCore L S ↔ ∀ v ∈ L, ¬ suppSet v ⊆ S) ∧
    (isKCore L S ↔ ∃ T : Set (Fin n), isInfoCoords L T ∧ S ⊆ T) ∧
    (isKCore L S ↔ columnsIndependent L S)

end Audit.A3858s41
