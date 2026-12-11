import Mathlib

set_option autoImplicit false

namespace Audit.A2240s1

def S1 (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ)

def Aminus3 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 0 n, (1 - 3 * ((n : ℚ) - 2 * (k : ℚ)) * S1 k) * ((Nat.choose n k : ℚ) ^ 3)⁻¹

def claim_1 : Prop :=
  ∀ n : ℕ,
    ((n : ℚ) + 2) ^ 4 * ((n : ℚ) + 3) ^ 2 * Aminus3 n +
    ((n : ℚ) + 1) ^ 3 * ((n : ℚ) + 3) ^ 2 * (2 * (n : ℚ) + 5) * Aminus3 (n + 1) +
    ((n : ℚ) + 1) ^ 3 * ((n : ℚ) + 2) ^ 3 * Aminus3 (n + 2) =
    (20 * (n : ℚ) ^ 3 + 138 * (n : ℚ) ^ 2 + 311 * (n : ℚ) + 229) * ((n : ℚ) + 1) ^ 2 +
    6 * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) * (2 * (n : ℚ) + 5) * ((n : ℚ) + 1) ^ 3 * S1 n

end Audit.A2240s1
