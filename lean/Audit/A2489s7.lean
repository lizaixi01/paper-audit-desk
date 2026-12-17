import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2489s7

set_option maxHeartbeats 100000 in
def printedTrinomial {K : Type} [Field K] (q m k : ℕ) (x : K) : K :=
  let r : ℤ := (q ^ (m / 2) : ℕ)
  x + x ^ ((k : ℤ) * r - ((k : ℤ) - 1)) + x ^ ((k : ℤ) + 1 - (k : ℤ) * r)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], ∀ q m k : ℕ,
    IsPrimePow q → ¬ (3 ∣ q) → 0 < m → Even m → 0 < k → Fintype.card K = q ^ m →
      (Function.Bijective (printedTrinomial (K := K) q m k) ↔
        m % 4 = 0 ∨ q % 3 = 1 ∨
          (m % 4 = 2 ∧ q % 3 = 2 ∧
            multiplicity 3 (q ^ (m / 2) + 1) ≤ multiplicity 3 k))

end Audit.A2489s7
