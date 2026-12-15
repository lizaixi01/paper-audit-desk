import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s6

def delta2 (q m : ℕ) : ℕ :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def claim_1 : Prop :=
  ∀ (q m : ℕ) (K : Type) [Field K] [Fintype K],
    q.Prime → Odd q → 4 ≤ m → Fintype.card K = q ^ m →
    ∀ (C : K → K → Prop) (c : K → K → K) (wt : K → ℕ)
      (tr : K → K) (η η' : K → ℤ) (ι : ℤ),
      (∀ a b, C a b) →
      (Odd m → q % 4 = 1 →
        ∀ a b,
          (∃! x : K,
            a ^ (q ^ ((m + 1) / 2)) * x ^ q + a * x +
              b ^ (q ^ ((m + 1) / 2)) = 0) →
          (wt (c a b) = delta2 q m + 1) ↔
            (a * b ≠ 0 ∧
              ∃ x0 : K,
                (a ^ (q ^ ((m + 1) / 2)) * x0 ^ q + a * x0 +
                  b ^ (q ^ ((m + 1) / 2)) = 0 ∧
                  ∀ x : K,
                    a ^ (q ^ ((m + 1) / 2)) * x ^ q + a * x +
                      b ^ (q ^ ((m + 1) / 2)) = 0 ↔ x = x0) ∧
              η' (-a) * η (tr (a * x0 ^ (1 + q ^ ((m + 1) / 2)))) = 1)) ∧
      (Odd m → q % 4 = 3 →
        ∀ a b,
          (∃! x : K,
            a ^ (q ^ ((m + 1) / 2)) * x ^ q + a * x +
              b ^ (q ^ ((m + 1) / 2)) = 0) →
          (wt (c a b) = delta2 q m + 1) ↔
            (a * b ≠ 0 ∧
              ∃ x0 : K,
                (a ^ (q ^ ((m + 1) / 2)) * x0 ^ q + a * x0 +
                  b ^ (q ^ ((m + 1) / 2)) = 0 ∧
                  ∀ x : K,
                    a ^ (q ^ ((m + 1) / 2)) * x ^ q + a * x +
                      b ^ (q ^ ((m + 1) / 2)) = 0 ↔ x = x0) ∧
              ι ^ (3 * m + 1) * η' (-a) *
                η (tr (a * x0 ^ (1 + q ^ ((m + 1) / 2)))) = 1)) ∧
      (Even m →
        ∀ a b,
          (wt (c a b) = delta2 q m + 1) ↔
            (a ^ (q ^ (m / 2)) + a ≠ 0 ∧ b ≠ 0 ∧
              tr (a * b ^ (1 + q ^ (m / 2)) /
                (a ^ (q ^ (m / 2)) + a) ^ 2) ≠ 0))

end Audit.A3424s6
