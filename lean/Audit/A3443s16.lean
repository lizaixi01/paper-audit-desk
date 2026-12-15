import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s16

def hammingWeight {n : ℕ} {F : Type} [Field F] [DecidableEq F] (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p s m N : ℕ), Nat.Prime p → 0 < s → 0 < m → 0 < N →
    N ∣ ((p ^ s) ^ m - 1) →
    Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N = 1 →
    ∀ (Fq Fr : Type) [Field Fq] [Field Fr] [Fintype Fq] [Fintype Fr]
      [Algebra Fq Fr] [DecidableEq Fq] [DecidableEq Fr],
      Fintype.card Fq = p ^ s →
      Fintype.card Fr = (p ^ s) ^ m →
      ∀ (α : Frˣ), orderOf α = (p ^ s) ^ m - 1 →
        let θ : Fr := (α : Fr) ^ N
        let code : Set (Fin (((p ^ s) ^ m - 1) / N) → Fq) :=
          {v | ∃ β : Fr, v = fun i : Fin (((p ^ s) ^ m - 1) / N) =>
            (Algebra.trace Fq Fr) (β * θ ^ (i : ℕ))}
        code ⊆ (Finset.univ : Finset (Fin (((p ^ s) ^ m - 1) / N) → Fq)) ∧
        Set.ncard code = (p ^ s) ^ m ∧
        (∀ v ∈ code, v ≠ 0 →
          hammingWeight v = (p ^ s - 1) * (p ^ s) ^ (m - 1) / N) ∧
        (∀ β : Fr, β ≠ 0 →
          hammingWeight (fun i : Fin (((p ^ s) ^ m - 1) / N) =>
            (Algebra.trace Fq Fr) (β * θ ^ (i : ℕ))) =
            (p ^ s - 1) * (p ^ s) ^ (m - 1) / N) ∧
        (Finset.univ.filter (fun β : Fr => β ≠ 0 ∧
          hammingWeight (fun i : Fin (((p ^ s) ^ m - 1) / N) =>
            (Algebra.trace Fq Fr) (β * θ ^ (i : ℕ))) =
            (p ^ s - 1) * (p ^ s) ^ (m - 1) / N)).card =
          (p ^ s) ^ m - 1

end Audit.A3443s16
