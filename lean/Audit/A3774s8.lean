import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s8

noncomputable def cDeltaEntry (K : Type*) [Field K] [Fintype K] (c : K) (d : ℕ) (b : K) : ℕ :=
  Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b}

noncomputable def cOmega (K : Type*) [Field K] [Fintype K] (c : K) (d : ℕ) (i : ℕ) : ℕ :=
  Set.ncard {b : K | cDeltaEntry K c d b = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ) (a b : ℤ) (K : Type*) [Field K] [Fintype K],
    Nat.Prime p →
    1 ≤ n →
    Even n →
    p % 4 = 1 →
    (p % 8 = 1 ∨ p % 8 = 5) →
    (p : ℤ) = a ^ 2 + b ^ 2 →
    Even b →
    (a + b) % 4 = 1 →
    Fintype.card K = p ^ n →
    ∀ c : K, c ^ 2 = -1 →
      ((cOmega K c ((p ^ n + 1) / 2) 0 : ℂ)
        = (1 / 8) * ((p : ℂ) ^ n + ((a : ℂ) + (b : ℂ) * Complex.I) ^ n
            + ((a : ℂ) - (b : ℂ) * Complex.I) ^ n + 5)) ∧
      ((cOmega K c ((p ^ n + 1) / 2) 1 : ℂ)
        = (1 / 4) * (3 * (p : ℂ) ^ n - ((a : ℂ) + (b : ℂ) * Complex.I) ^ n
            - ((a : ℂ) - (b : ℂ) * Complex.I) ^ n - 5)) ∧
      ((cOmega K c ((p ^ n + 1) / 2) 2 : ℂ)
        = (1 / 8) * ((p : ℂ) ^ n + ((a : ℂ) + (b : ℂ) * Complex.I) ^ n
            + ((a : ℂ) - (b : ℂ) * Complex.I) ^ n + 5))

end Audit.A3774s8
