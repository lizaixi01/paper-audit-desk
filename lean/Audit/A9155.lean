import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9155

def elementarySymmetricSet {F : Type} [Field F] [Fintype F] (A : Finset F) (i : ℕ) : F :=
  by
    classical
    exact ∑ s ∈ A.powersetCard i, ∏ x ∈ s, x

noncomputable def completeSymmetricSet {F : Type} [Field F] [Fintype F] (A : Finset F) (i : ℕ) : F :=
  by
    classical
    exact ∑ e ∈ (Finset.univ : Finset (A → Fin (i + 1))).filter
        (fun e => ∑ x : A, (e x).val = i),
      ∏ x : A, (x : F) ^ (e x).val

def claim_1 : Prop := by
  classical
  exact ∀ (q p r m : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
    Nat.Prime p → Odd p → 0 < r → q = p ^ r → Fintype.card F = q →
    ∀ I : Finset F, I.card = m → (∀ x ∈ I, x ≠ 0) →
      ∀ i : ℕ, 1 ≤ i → i ≤ m →
        completeSymmetricSet I i ≠ 0 ↔
          elementarySymmetricSet ((Finset.univ.filter (fun x : F => x ≠ 0)) \ I) i ≠ 0

end Audit.A9155
