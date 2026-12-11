import Mathlib

set_option autoImplicit false

namespace Audit.A1633s19

noncomputable def quadChar (K : Type) [Field K] (x : K) : ℤ := by
  classical
  exact if x = 0 then 0 else if IsSquare x then 1 else -1

noncomputable def T1count (K : Type) [Field K] (u : K) : ℕ :=
  Nat.card {z : K // z ≠ 0 ∧ quadChar K ((u + 1) * z) = -1 ∧ quadChar K (z ^ 2 - 4 * (u + 1) * z) = 1 ∧ quadChar K (z ^ 2 - 4 * z + 4 * u ^ 2) = 1}

noncomputable def T2count (K : Type) [Field K] (u : K) : ℕ :=
  Nat.card {z : K // z ≠ 0 ∧ quadChar K ((u + 1) * z) = 1 ∧ quadChar K (z ^ 2 + 4 * (u - 1) * z) = 1 ∧ quadChar K (z ^ 2 - 4 * z + 4 * u ^ 2) = 1}

noncomputable def Gamma0count (K : Type) [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, quadChar K ((u + 1) * x ^ 3 - 4 * (u + 1) * x ^ 2 + 4 * u ^ 2 * (u + 1))

noncomputable def Gamma1count (K : Type) [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, quadChar K ((u + 1) ^ 2 * x ^ 3 + (u ^ 2 - 2 * u - 2) * x ^ 2 + (1 - u ^ 2) * x)

noncomputable def Gamma2count (K : Type) [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, quadChar K ((u + 1) * x ^ 3 - 4 * (u + 2) * (u + 1) * x ^ 2 + 4 * (u + 2) ^ 2 * (u + 1) * x - 16 * u ^ 2 * (u + 1) ^ 2)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K],
    Nat.Prime p → Odd p → p % 4 = 3 → Odd n → 0 < n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    CharP K p → Fintype.card K = p ^ n →
    ∀ u : K, quadChar K (u + 1) = quadChar K (u - 1) →
      T1count K (-u) = T2count K u ∧
      8 * (T1count K u : ℤ) = (p ^ n : ℤ) - 7 - Gamma0count K u + Gamma1count K u - Gamma2count K u

end Audit.A1633s19
