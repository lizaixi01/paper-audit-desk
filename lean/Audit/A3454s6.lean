import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s6

noncomputable def wt {K : Type*} [Field K] {n : ℕ} (c : Fin n → K) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => c i ≠ 0).card

def IsEuclidDual {K : Type*} [Field K] {n : ℕ} (C : Submodule K (Fin n → K))
    (b : Fin n → K) : Prop :=
  ∀ c ∈ C, ∑ i, b i * c i = 0

def IsLCD {K : Type*} [Field K] {n : ℕ} (C : Submodule K (Fin n → K)) : Prop :=
  ∀ x : Fin n → K, x ∈ C → IsEuclidDual C x → x = 0

def IsCodeParams {K : Type*} [Field K] {n : ℕ} (C : Submodule K (Fin n → K))
    (k d : ℕ) : Prop :=
  Module.finrank K C = k ∧
  (∀ c ∈ C, c ≠ 0 → d ≤ wt c) ∧
  ((k = 0 ∧ d = n + 1) ∨
    (k ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ wt c = d))

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], p.Prime → 0 < m →
    ∀ (n k d : ℕ) (C : Submodule (GaloisField p m) (Fin n → GaloisField p m)),
      IsCodeParams C k d →
      ((p = 2 →
        (k ≤ p ^ m - 2 ∨ n - k ≤ p ^ m - 2)) ∧
       (Odd p →
        (k ≤ (p ^ m - 3) / 2 ∨ n - k ≤ (p ^ m - 3) / 2))) →
      ∃ D : Submodule (GaloisField p m) (Fin n → GaloisField p m),
        IsCodeParams D k d ∧ IsLCD D

end Audit.A3454s6
