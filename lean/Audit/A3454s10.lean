import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s10

open Classical in
noncomputable def hammingDist {n : ℕ} {F : Type*} [Field F]
    (x y : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ y i)).card

open Classical in
noncomputable def codeMinDist {n : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d}

noncomputable def euclideanDual (F : Type*) [Field F] (n : ℕ)
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {b : Fin n → F | ∀ c ∈ C, ∑ i : Fin n, b i * c i = 0}
  zero_mem' := by
    intro c hc
    simp
  add_mem' := by
    intro a b ha hb c hc
    have h : ∑ i : Fin n, (a + b) i * c i
        = (∑ i : Fin n, a i * c i) + ∑ i : Fin n, b i * c i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.add_apply, add_mul]
    rw [h, ha c hc, hb c hc, add_zero]
  smul_mem' := by
    intro a b hb c hc
    have h : ∑ i : Fin n, (a • b) i * c i = a * ∑ i : Fin n, b i * c i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [h, hb c hc, mul_zero]

noncomputable def IsEuclideanLCD {n : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Fin n → F)) : Prop :=
  C ⊓ euclideanDual F n C = ⊥

noncomputable def IsMDSCode {n : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Fin n → F)) : Prop :=
  codeMinDist C = n + 1 - Module.finrank F C

noncomputable def claim_1 : Prop :=
  ∀ m : ℕ, 1 < m →
    (∃ C : Submodule (GaloisField 2 m) (Fin (2 ^ m + 2) → GaloisField 2 m),
      Module.finrank (GaloisField 2 m) C = 3 ∧
      codeMinDist C = 2 ^ m ∧
      IsEuclideanLCD C ∧ IsMDSCode C) ∧
    (∃ C : Submodule (GaloisField 2 m) (Fin (2 ^ m + 2) → GaloisField 2 m),
      Module.finrank (GaloisField 2 m) C = 2 ^ m - 1 ∧
      codeMinDist C = 4 ∧
      IsEuclideanLCD C ∧ IsMDSCode C)

end Audit.A3454s10
