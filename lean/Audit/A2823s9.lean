import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s9

open scoped BigOperators

def matrixTraceProduct {F : Type*} [Field F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i : Fin k, ∑ j : Fin m, M i j * N i j

def matrixColumnSpace {F : Type*} [Field F] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) F) : Submodule F (Fin k → F) :=
  Submodule.span F (Set.range (fun j : Fin m => fun i : Fin k => M i j))

def matricesWithColumnsIn {F : Type*} [Field F] {k m : ℕ}
    (U : Submodule F (Fin k → F)) : Set (Matrix (Fin k) (Fin m) F) :=
  {M | matrixColumnSpace M ≤ U}

def vectorDual {F : Type*} [Field F] {k : ℕ}
    (U : Submodule F (Fin k → F)) : Submodule F (Fin k → F) where
  carrier := {x | ∀ u ∈ U, ∑ i : Fin k, u i * x i = 0}
  zero_mem' := by
    intro u hu
    simp
  add_mem' := by
    intro x y hx hy u hu
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx u hu, hy u hu, add_zero]
  smul_mem' := by
    intro a x hx u hu
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i : Fin k, u i * (a * x i) = a * ∑ i : Fin k, u i * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [hx u hu, mul_zero]

def matrixCodeDual {F : Type*} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Set (Matrix (Fin k) (Fin m) F) :=
  {N | ∀ M ∈ C, matrixTraceProduct M N = 0}

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F],
    IsPrimePow (Fintype.card F) →
    ∀ (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F))
      (U : Submodule F (Fin k → F)),
      let s : ℕ := Module.finrank F U
      (Nat.card {M : Matrix (Fin k) (Fin m) F //
        M ∈ C ∧ M ∈ matricesWithColumnsIn U} : ℚ) =
      (Nat.card C : ℚ) / ((Fintype.card F : ℚ) ^ (m * (k - s))) *
      (Nat.card {N : Matrix (Fin k) (Fin m) F //
        N ∈ matrixCodeDual C ∧ N ∈ matricesWithColumnsIn (vectorDual U)} : ℚ)

end Audit.A2823s9
