import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s14

noncomputable def EuclideanDual {K : Type} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * c i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hx c hc, hy c hc, add_zero]
  smul_mem' := by
    intro a x hx c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, hx c hc, mul_zero]

def IsLCD {K : Type} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  C ⊓ EuclideanDual C = ⊥

noncomputable def CodewordWeight {K : Type} [Field K] {n : ℕ}
    (c : Fin n → K) : ℕ := by
  classical
  exact Finset.card (Finset.univ.filter (fun i => c i ≠ 0))

noncomputable def IsMDS {K : Type} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  ∀ c ∈ C, c ≠ 0 → n + 1 - Module.finrank K C ≤ CodewordWeight c

def claim_1 : Prop :=
  ∀ (q : ℕ), IsPrimePow q → 3 < q →
    ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q →
      ∀ k n : ℕ, k ≤ n →
        ((n ≤ q + 1) ∨
          (∃ m : ℕ, 0 < m ∧ q = 2 ^ m ∧ n = q + 2 ∧ (k = 3 ∨ k = q - 1))) →
        ∃ C : Submodule K (Fin n → K),
          Module.finrank K C = k ∧ IsLCD C ∧ IsMDS C

end Audit.A3454s14
