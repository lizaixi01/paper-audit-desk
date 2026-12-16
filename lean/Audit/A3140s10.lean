import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s10

noncomputable def trc (p m : ℕ) {F : Type*} [Field F] (x : F) : F :=
  ∑ i ∈ Finset.range m, x ^ (p ^ i)

noncomputable def goldQ (p m j t : ℕ) {F : Type*} [Field F] (α : F) (x : F) : F :=
  trc p m (α ^ t * x ^ (p ^ j + 1))

noncomputable def DQset (p m j t : ℕ) {F : Type*} [Field F] (α : F) : Set F :=
  {x | x ≠ 0 ∧ goldQ p m j t α x = 0}

noncomputable def wtAt (p m j t : ℕ) {F : Type*} [Field F] (α : F) (b : F) : ℕ :=
  {x ∈ DQset p m j t α | trc p m (b * x) ≠ 0}.ncard

def claim_1 : Prop :=
  ∀ (p m j t : ℕ),
    Nat.Prime p → p ≠ 2 → 0 < m → 1 ≤ j → j ≤ m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ m →
    ∀ α : F, IsPrimitiveRoot α (p ^ m - 1) → t ≤ p ^ m - 2 →
    ¬ ((p ^ Nat.gcd (2 * j) m - 1 : ℤ) ∣
        (((p ^ m - 1) / 2 : ℕ) : ℤ) - (t : ℤ) * ((p ^ j - 1 : ℕ) : ℤ)) →
    Function.Injective
      (fun b : F => fun x : ↥(DQset p m j t α) => (trc p m (b * (x : F)) : F)) ∧
    ((Odd m →
      (DQset p m j t α).ncard = p ^ (m - 1) - 1 ∧
      {b : F | wtAt p m j t α b = (p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2))}.ncard =
        (p - 1) / 2 * (p ^ (m - 1) + p ^ ((m - 1) / 2)) ∧
      {b : F | wtAt p m j t α b = (p - 1) * p ^ (m - 2)}.ncard = p ^ (m - 1) - 1 ∧
      {b : F | wtAt p m j t α b = (p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2))}.ncard =
        (p - 1) / 2 * (p ^ (m - 1) - p ^ ((m - 1) / 2))) ∧
    (Even m →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (((DQset p m j t α).ncard : ℤ) =
          ((p ^ (m - 1) : ℕ) : ℤ) + ε * ((p - 1 : ℕ) : ℤ) * ((p ^ ((m - 2) / 2) : ℕ) : ℤ) - 1) ∧
        {b : F | (wtAt p m j t α b : ℤ) = ((p - 1 : ℕ) : ℤ) * ((p ^ (m - 2) : ℕ) : ℤ)}.ncard =
          (((p ^ (m - 1) : ℕ) : ℤ) + ε * ((p - 1 : ℕ) : ℤ) * ((p ^ ((m - 2) / 2) : ℕ) : ℤ) - 1).toNat ∧
        {b : F | (wtAt p m j t α b : ℤ) =
          ((p - 1 : ℕ) : ℤ) *
            (((p ^ (m - 2) : ℕ) : ℤ) + ε * ((p ^ ((m - 2) / 2) : ℕ) : ℤ))}.ncard =
          (((p - 1 : ℕ) : ℤ) *
            (((p ^ (m - 1) : ℕ) : ℤ) - ε * ((p ^ ((m - 2) / 2) : ℕ) : ℤ))).toNat))

end Audit.A3140s10
