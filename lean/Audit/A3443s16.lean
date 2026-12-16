import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s16

noncomputable def hamWeight {n : ℕ} {F : Type*} [Zero F] (v : Fin n → F) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => v i ≠ 0).card

noncomputable def irreducibleCode (Fq Fr : Type*) [Field Fq] [Field Fr] [Algebra Fq Fr]
    (θ : Fr) (n : ℕ) : Submodule Fq (Fin n → Fq) :=
  LinearMap.range
    (LinearMap.pi fun i : Fin n =>
      (Algebra.trace Fq Fr).comp (LinearMap.mul Fq Fr (θ ^ (i : ℕ))))

def claim_1 : Prop :=
  ∀ (p s m N : ℕ), Nat.Prime p → 0 < s → 0 < m → 1 < N →
    N ∣ ((p ^ s) ^ m - 1) →
    Nat.gcd (((p ^ s) ^ m - 1) / ((p ^ s) - 1)) N = 1 →
    ∀ (Fq Fr : Type*) [Field Fq] [Field Fr] [Algebra Fq Fr] [Fintype Fq] [Fintype Fr],
      Fintype.card Fq = p ^ s →
      Fintype.card Fr = (p ^ s) ^ m →
      ∃ a : Frˣ, orderOf a = (p ^ s) ^ m - 1 ∧
        Module.finrank Fq
          (irreducibleCode Fq Fr ((a : Fr) ^ N) (((p ^ s) ^ m - 1) / N)) = m ∧
        (∀ v : Fin (((p ^ s) ^ m - 1) / N) → Fq,
          v ∈ irreducibleCode Fq Fr ((a : Fr) ^ N) (((p ^ s) ^ m - 1) / N) →
          v ≠ 0 → hamWeight v = ((p ^ s - 1) * (p ^ s) ^ (m - 1) / N)) ∧
        ({v : Fin (((p ^ s) ^ m - 1) / N) → Fq |
          v ∈ irreducibleCode Fq Fr ((a : Fr) ^ N) (((p ^ s) ^ m - 1) / N) ∧
          hamWeight v = ((p ^ s - 1) * (p ^ s) ^ (m - 1) / N)}).ncard =
          (p ^ s) ^ m - 1 ∧
        ({v : Fin (((p ^ s) ^ m - 1) / N) → Fq |
          v ∈ irreducibleCode Fq Fr ((a : Fr) ^ N) (((p ^ s) ^ m - 1) / N) ∧
          hamWeight v = 0}).ncard = 1

end Audit.A3443s16
