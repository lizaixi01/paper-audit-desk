import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s16

def traceProduct {F : Type} [Semiring F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i : Fin k, ∑ j : Fin m, M i j * N i j

def dualCode {F : Type} [CommRing F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, traceProduct M N = 0}
  add_mem' {N P} hN hP M hM := by
    have h1 : (∑ i : Fin k, ∑ j : Fin m, M i j * N i j) = 0 := hN M hM
    have h2 : (∑ i : Fin k, ∑ j : Fin m, M i j * P i j) = 0 := hP M hM
    simp only [Set.mem_setOf_eq, traceProduct, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h1, h2, add_zero]
  zero_mem' M _ := by
    simp only [Set.mem_setOf_eq, traceProduct, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
  smul_mem' a N hN M hM := by
    have h1 : (∑ i : Fin k, ∑ j : Fin m, M i j * N i j) = 0 := hN M hM
    simp only [Set.mem_setOf_eq, traceProduct, Matrix.smul_apply, smul_eq_mul, mul_left_comm,
      ← Finset.mul_sum]
    rw [h1, mul_zero]

noncomputable def minrk {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf {d : ℕ | ∃ M ∈ C, 0 < M.rank ∧ M.rank = d}

noncomputable def isMRD {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  C = ⊥ ∨ Module.finrank F C = max k m * (min k m - minrk C + 1)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      C ≠ ⊥ → C ≠ ⊤ →
      minrk (dualCode C) ≤ min k m - minrk C + 2 ∧
      (minrk (dualCode C) = min k m - minrk C + 2 ↔ isMRD C)

end Audit.A2823s16
