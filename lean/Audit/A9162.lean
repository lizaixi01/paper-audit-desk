import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9162

def elementarySymmetricSet {F : Type} [Field F] [Fintype F] (A : Finset F) (i : ℕ) : F :=
  by
    classical
    exact ∑ s ∈ A.powersetCard i, ∏ x ∈ s, x

def claim_1 : Prop := by
  classical
  exact ∀ (q p r k δ m : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
    Nat.Prime p → 0 < r → q = p ^ r → Fintype.card F = q →
    1 ≤ δ → δ ≤ k - 1 → q ≥ 2 * (k - δ) + 1 → 0 < m →
    k - δ ≤ m → m ≤ q - 1 - (k - δ) →
    ∃ J : Finset F, J.card = m ∧ (∀ x ∈ J, x ≠ 0) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k - δ → elementarySymmetricSet J i ≠ 0

end Audit.A9162
