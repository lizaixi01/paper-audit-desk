import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s19

def hammingWeight {n : ℕ} {K : Type} [Field K] [DecidableEq K] (c : Fin n → K) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

def hermitianDual (q : ℕ) {n : ℕ} {K : Type} [Field K]
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * (c i) ^ q = 0}
  add_mem' := by
    intro a b ha hb c hc
    have ha' := ha c hc
    have hb' := hb c hc
    have hsum : (∑ i, (a + b) i * c i ^ q) =
        (∑ i, a i * c i ^ q) + ∑ i, b i * c i ^ q := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.add_apply, add_mul]
    rw [hsum, ha', hb', add_zero]
  zero_mem' := by
    intro c hc
    simp
  smul_mem' := by
    intro r b hb c hc
    have h := hb c hc
    have hsum : (∑ i, (r • b) i * c i ^ q) = r * ∑ i, b i * c i ^ q := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsum, h, mul_zero]

def isHermitianLCD (q : ℕ) {n : ℕ} {K : Type} [Field K]
    (C : Submodule K (Fin n → K)) : Prop :=
  C ⊓ hermitianDual q C = ⊥

def hasMinimumDistance {n : ℕ} {K : Type} [Field K] [DecidableEq K]
    (C : Submodule K (Fin n → K)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingWeight c) ∧
    ((∃ c ∈ C, c ≠ 0) → ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = d)

def claim_1 : Prop :=
  ∀ (p m k n : ℕ), Nat.Prime p → 0 < m →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = (p ^ m) ^ 2 →
      (k : ℤ) ≤ ((p ^ m : ℕ) : ℤ) - 2 →
      (k : ℤ) ≤ (n : ℤ) →
      (n : ℤ) ≤ ((p ^ m : ℕ) : ℤ) + 1 →
      (∃ C : Submodule K (Fin n → K),
        Module.finrank K C = k ∧
        hasMinimumDistance C (n - k + 1) ∧
        isHermitianLCD (p ^ m) C) ∧
      (∃ C : Submodule K (Fin n → K),
        Module.finrank K C = n - k ∧
        hasMinimumDistance C (k + 1) ∧
        isHermitianLCD (p ^ m) C)

end Audit.A3454s19
