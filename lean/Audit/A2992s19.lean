import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2992s19

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p t : ℕ, Nat.Prime p ∧ 0 < t ∧ q = p ^ t

def hammingWeight {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (v : Fin n → K) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def hermitianDual {K : Type*} [Field K] {n : ℕ} (q : ℕ)
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {v | ∀ w ∈ C, ∑ i, v i * (w i) ^ q = 0}
  add_mem' := by
    intro a b ha hb w hw
    have h1 := ha w hw
    have h2 := hb w hw
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  zero_mem' := by
    intro w hw
    simp
  smul_mem' := by
    intro c v hv w hw
    have h := hv w hw
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h, mul_zero]

def hermitianHull {K : Type*} [Field K] {n : ℕ} (q : ℕ)
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  C ⊓ hermitianDual q C

def IsLinearCode {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) (k d : ℤ) : Prop :=
  (Module.finrank K C : ℤ) = k ∧
    (∀ v ∈ C, v ≠ 0 → d ≤ (hammingWeight v : ℤ)) ∧
    (∃ v ∈ C, v ≠ 0 ∧ (hammingWeight v : ℤ) = d)

def IsMDS_EAQECC (n k d c : ℤ) : Prop :=
  0 ≤ c ∧ c ≤ n - 1 ∧ n + c - k = 2 * (d - 1)

def claim_1 : Prop :=
  ∀ q n k : ℕ,
    2 < q →
    IsPrimePower q →
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ q + 1 ∧ Nat.Coprime n q ∧
      (n = (q - 1) * r ∨ n = (q - 1) * r + 1)) →
    q - 1 ≤ k →
    k < 2 * (q - 1) →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = q ^ 2 →
      ∃ C₁ : Submodule K (Fin n → K), ∃ C₂ : Submodule K (Fin n → K),
        IsLinearCode C₁ (k : ℤ) ((n : ℤ) - (k : ℤ) + 1) ∧
        IsLinearCode C₂ ((n : ℤ) - (k : ℤ)) ((k : ℤ) + 1) ∧
        (Module.finrank K (hermitianHull q C₁) : ℤ) = (k : ℤ) - 2 ∧
        IsMDS_EAQECC (n : ℤ) 2 ((n : ℤ) - (k : ℤ) + 1) ((n : ℤ) - 2 * (k : ℤ) + 2) ∧
        IsMDS_EAQECC (n : ℤ) ((n : ℤ) - 2 * (k : ℤ) + 2) ((k : ℤ) + 1) 2

end Audit.A2992s19
