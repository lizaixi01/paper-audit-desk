import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s41

def suppOf {n : ℕ} {F : Type*} [Field F] (v : Fin n → F) : Set (Fin n) :=
  {i | v i ≠ 0}

def orthSub {n : ℕ} {F : Type*} [Field F]
    (L : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {w | ∀ v ∈ L, ∑ i, v i * w i = 0}
  add_mem' := by
    intro a b ha hb v hv
    simp only [Set.mem_setOf_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      ha v hv, hb v hv, add_zero]
  zero_mem' := by
    intro v hv
    simp only [Set.mem_setOf_eq, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  smul_mem' := by
    intro c a ha v hv
    have h : ∑ i, v i * (c • a) i = c * ∑ i, v i * a i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Set.mem_setOf_eq] at *
    rw [h, ha v hv, mul_zero]

def colOf {n : ℕ} {F : Type*} [Field F]
    (L : Submodule F (Fin n → F)) (j : Fin n) :
    Module.Dual F (orthSub L) :=
  (LinearMap.proj j).comp (orthSub L).subtype

def kCore {n : ℕ} {F : Type*} [Field F]
    (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ suppOf v ⊆ (S : Set (Fin n))

def infoCoords {n : ℕ} {F : Type*} [Field F]
    (L : Submodule F (Fin n → F)) (I : Finset (Fin n)) : Prop :=
  I.card = Module.finrank F (orthSub L) ∧
    LinearIndependent F fun i : I => colOf L i

def columnsIndependent {n : ℕ} {F : Type*} [Field F]
    (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  LinearIndependent F fun s : S => colOf L s

def claim_1 : Prop :=
  ∀ (n : ℕ) (F : Type*) [Field F] [Finite F]
    (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) (k : ℕ),
    S.card = k →
      (kCore L S ↔ ∃ I : Finset (Fin n), infoCoords L I ∧ S ⊆ I) ∧
      (kCore L S ↔ columnsIndependent L S)

end Audit.A3806s41
