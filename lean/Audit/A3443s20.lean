import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s20

noncomputable def claim_1_code (Fq Fr : Type) [Field Fq] [Field Fr] [Algebra Fq Fr]
    [Fintype Fr] (α : Fr) (N n : ℕ) : Set (Fin n → Fq) :=
  Set.range (fun β : Fr => fun i : Fin n => Algebra.trace Fq Fr (β * (α ^ N) ^ (i : ℕ)))

noncomputable def claim_1_wt (Fq : Type) [Field Fq] [DecidableEq Fq] (n : ℕ)
    (x : Fin n → Fq) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p s m N : ℕ), Nat.Prime p → 1 ≤ s → 1 ≤ m → 1 < N →
    N ∣ ((p ^ s) ^ m - 1) →
    Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N = 3 → p % 3 = 2 →
    ∀ (Fq Fr : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field Fr] [Fintype Fr]
      [Algebra Fq Fr], Fintype.card Fq = p ^ s → Fintype.card Fr = (p ^ s) ^ m →
      ∀ (α : Fr), IsPrimitiveRoot α ((p ^ s) ^ m - 1) →
        let n : ℕ := ((p ^ s) ^ m - 1) / N
        let C : Set (Fin n → Fq) := claim_1_code Fq Fr α N n
        let t : ℕ := p ^ (s * m / 2)
        let w : (Fin n → Fq) → ℕ := claim_1_wt Fq n
        (s * m % 4 = 0 →
          Module.finrank Fq (Submodule.span Fq C) = m ∧
          (∀ x ∈ C, x ≠ 0 → (p ^ s - 1) * ((p ^ s) ^ m - t) / (N * p ^ s) ≤ w x) ∧
          (∃ x ∈ C, w x = (p ^ s - 1) * ((p ^ s) ^ m - t) / (N * p ^ s)) ∧
          Set.ncard {x | x ∈ C ∧ w x = 0} = 1 ∧
          Set.ncard {x | x ∈ C ∧ w x = (p ^ s - 1) * ((p ^ s) ^ m - t) / (N * p ^ s)}
            = 2 * ((p ^ s) ^ m - 1) / 3 ∧
          Set.ncard {x | x ∈ C ∧ w x = (p ^ s - 1) * ((p ^ s) ^ m + 2 * t) / (N * p ^ s)}
            = ((p ^ s) ^ m - 1) / 3 ∧
          (∀ x ∈ C, w x = 0 ∨
            w x = (p ^ s - 1) * ((p ^ s) ^ m - t) / (N * p ^ s) ∨
            w x = (p ^ s - 1) * ((p ^ s) ^ m + 2 * t) / (N * p ^ s))) ∧
        (s * m % 4 = 2 →
          Module.finrank Fq (Submodule.span Fq C) = m ∧
          (∀ x ∈ C, x ≠ 0 → (p ^ s - 1) * ((p ^ s) ^ m - 2 * t) / (N * p ^ s) ≤ w x) ∧
          (∃ x ∈ C, w x = (p ^ s - 1) * ((p ^ s) ^ m - 2 * t) / (N * p ^ s)) ∧
          Set.ncard {x | x ∈ C ∧ w x = 0} = 1 ∧
          Set.ncard {x | x ∈ C ∧ w x = (p ^ s - 1) * ((p ^ s) ^ m - 2 * t) / (N * p ^ s)}
            = ((p ^ s) ^ m - 1) / 3 ∧
          Set.ncard {x | x ∈ C ∧ w x = (p ^ s - 1) * ((p ^ s) ^ m + t) / (N * p ^ s)}
            = 2 * ((p ^ s) ^ m - 1) / 3 ∧
          (∀ x ∈ C, w x = 0 ∨
            w x = (p ^ s - 1) * ((p ^ s) ^ m - 2 * t) / (N * p ^ s) ∨
            w x = (p ^ s - 1) * ((p ^ s) ^ m + t) / (N * p ^ s)))

end Audit.A3443s20
