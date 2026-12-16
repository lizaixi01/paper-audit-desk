import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s20

noncomputable def hammingWeight {n : ℕ} {F : Type*} [Field F] (c : Fin n → F) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => c i ≠ 0).card

def ExistsHermitianLCDMDSCode (p m n k : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : Submodule (GaloisField p (2 * m)) (Fin n → GaloisField p (2 * m)),
    Module.finrank (GaloisField p (2 * m)) C = k ∧
    (∀ c ∈ C, c ≠ 0 → n + 1 - k ≤ hammingWeight c) ∧
    (∀ x ∈ C, (∀ c ∈ C, ∑ i, x i * (c i) ^ (p ^ m) = 0) → x = 0)

def claim_1 : Prop :=
  ∀ (p m k n : ℕ) (hp : p.Prime), 0 < m → 0 ≤ k → k ≤ n →
    ((n ≤ p ^ m + 1 ∧ (k ≤ p ^ m - 2 ∨ n - k ≤ p ^ m - 2)) ∨
      (Odd (p ^ m) ∧ ∃ k0 : ℕ, 0 < k0 ∧ k0 ∣ (p ^ m) ^ 2 - 1 ∧
        ¬ k0 ∣ (p ^ m + 1) ∧ k0 < (p ^ m) ^ 2 - 1 ∧
        ((n = 2 * k0 ∧ k = k0) ∨ (n = 2 * k0 + 1 ∧ k = k0) ∨
          (n = 2 * k0 + 2 ∧ k = k0))) ∨
      (∃ t : ℕ, p ^ m = 2 ^ t ∧ 8 ≤ p ^ m ∧ n = p ^ m + 2 ∧
        (k = 3 ∨ k = p ^ m - 1))) →
    @ExistsHermitianLCDMDSCode p m n k ⟨hp⟩

end Audit.A3454s20
