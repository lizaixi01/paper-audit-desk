import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s9

noncomputable def weight {F : Type} [Field F] {n : ℕ} (c : Fin n → F) : ℕ :=
  Nat.card {i // c i ≠ 0}

noncomputable def hasCodeParams {F : Type} [Field F] {n k d : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧
  (∀ v ∈ C, v ≠ 0 → d ≤ weight v) ∧
  ((∀ v ∈ C, v = 0) ∨ ∃ v ∈ C, v ≠ 0 ∧ weight v = d)

noncomputable def isLCDMDSCode {F : Type} [Field F] {n k d : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  hasCodeParams (k := k) (d := d) C ∧
  d = n + 1 - k ∧
  (∀ v : Fin n → F, v ∈ C → (∀ c : Fin n → F, c ∈ C → ∑ i, v i * c i = 0) → v = 0)

def claim_1 : Prop :=
  ∀ (p m k n : ℕ) (F : Type) [Field F] [Fintype F],
    Nat.Prime p →
    0 < m →
    Fintype.card F = p ^ m →
    k ≤ n →
    n ≤ p ^ m + 1 →
    (p = 2 → k ≤ p ^ m - 2) →
    (Odd p → k ≤ (p ^ m - 3) / 2) →
    ∃ C₁ : Submodule F (Fin n → F), ∃ C₂ : Submodule F (Fin n → F),
      isLCDMDSCode (n := n) (k := k) (d := n - k + 1) C₁ ∧
      isLCDMDSCode (n := n) (k := n - k) (d := k + 1) C₂

end Audit.A3454s9
