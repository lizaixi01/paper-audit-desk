import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s17

noncomputable def hammingWeight {Fq : Type} [Field Fq] {n : ℕ} (c : Fin n → Fq) : ℕ :=
  letI : DecidableEq Fq := Classical.decEq Fq
  (Finset.univ.filter fun i => c i ≠ 0).card

noncomputable def codeword {Fq Fr : Type} [Field Fq] [Field Fr] [Algebra Fq Fr] (θ : Fr) (n : ℕ) (β : Fr) : Fin n → Fq :=
  fun i => Algebra.trace Fq Fr (β * θ ^ i.val)

def claim_1 : Prop :=
  ∀ (p s m N : ℕ) (Fq Fr : Type) [Field Fq] [Field Fr] [Algebra Fq Fr] [Fintype Fq] [Fintype Fr] [CharP Fq p],
    Nat.Prime p → 0 < s → 0 < m → 0 < N → N ∣ (p ^ s) ^ m - 1 →
    Fintype.card Fq = p ^ s → Fintype.card Fr = (p ^ s) ^ m →
    ∀ (α : Fr) (hα : α ≠ 0), orderOf (Units.mk0 α hα) = Fintype.card Fr - 1 →
      ((Module.finrank Fq (Submodule.span Fq (Set.range (codeword (Fq := Fq) (α ^ N) (((p ^ s) ^ m - 1) / N)))) = m ∧
        ∀ β₁ β₂ : Fr,
          codeword (Fq := Fq) (α ^ N) (((p ^ s) ^ m - 1) / N) β₁ ≠ (0 : Fin (((p ^ s) ^ m - 1) / N) → Fq) →
          codeword (Fq := Fq) (α ^ N) (((p ^ s) ^ m - 1) / N) β₂ ≠ (0 : Fin (((p ^ s) ^ m - 1) / N) → Fq) →
          hammingWeight (Fq := Fq) (codeword (Fq := Fq) (α ^ N) (((p ^ s) ^ m - 1) / N) β₁) =
            hammingWeight (Fq := Fq) (codeword (Fq := Fq) (α ^ N) (((p ^ s) ^ m - 1) / N) β₂))
        ↔ Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N = 1)

end Audit.A3443s17
