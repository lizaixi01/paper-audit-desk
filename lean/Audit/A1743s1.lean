import Mathlib

set_option autoImplicit false

namespace Audit.A1743s1

noncomputable def op_2_1 (n k : ℕ) : ℕ :=
  Nat.card { p : (ℕ → ℕ) × (ℕ → Bool) //
    p.1 0 = 0 ∧ p.2 0 = false ∧
    (∀ i, n < i → p.1 i = 0 ∧ p.2 i = false) ∧
    (∑ i ∈ Finset.range (n + 1), i * (p.1 i + (if p.2 i then 1 else 0)) = n) ∧
    (∃ m, 2 * k + 1 ≤ m ∧ m % 4 = (2 * k + 1) % 4 ∧ p.1 m = 0 ∧
      ∀ t, Odd t → t < m → p.1 t ≠ 0) }

noncomputable def qpochInf (a q : ℂ) : ℂ :=
  ∏' i : ℕ, (1 - a * q ^ i)

def claim_1 : Prop :=
  ∀ (k : ℕ) (q : ℂ), 1 ≤ k → ‖q‖ < 1 →
    ((∑' n : ℕ, (op_2_1 (n + 1) (k + 1) : ℂ)) =
      qpochInf (-q) q * (∑' j : ℕ, q ^ (∑ t ∈ Finset.range (k + 2 * j + 1), (2 * t + 1)) * (1 - q ^ (2 * k + 4 * j + 3)) / qpochInf q q)) ∧
    ((qpochInf (-q) q * (∑' j : ℕ, q ^ (∑ t ∈ Finset.range (k + 2 * j + 1), (2 * t + 1)) * (1 - q ^ (2 * k + 4 * j + 3)) / qpochInf q q)) =
      qpochInf (-q) q / qpochInf q q * (∑' j : ℕ, q ^ ((k + 2 * j + 1) ^ 2) * (1 - q ^ (2 * k + 4 * j + 3))))

end Audit.A1743s1
