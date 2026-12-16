import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1893s2

noncomputable def tanNum (n : ℕ) : ℝ :=
  iteratedDeriv n Real.tan 0

noncomputable def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    tanNum (2 * m - 1) =
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) * ((m : ℝ) - (k : ℝ)) ^ (2 * m - 1)) +
      2 * (∑ k ∈ Finset.Icc 1 (m - 1), (-1 : ℝ) ^ k *
        (∑ l ∈ Finset.range (m - k), (-1 : ℝ) ^ l * (Nat.choose (2 * m) l : ℝ) * ((m : ℝ) - (k : ℝ) - (l : ℝ)) ^ (2 * m - 1))) ∧
    tanNum (2 * m - 1) =
      (-1 : ℝ) ^ m * (∑ l ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ l * (1 / (2 : ℝ) ^ l) *
        ((1 / (l : ℝ) - 1 / ((m : ℝ) + 1)) * (Nat.choose (2 * m + 1) l : ℝ) *
        (∑ q ∈ Finset.range (l + 1), (Nat.choose l q : ℝ) * ((2 * (q : ℝ) - (l : ℝ)) ^ (2 * m))))) ∧
    tanNum (2 * m + 1) =
      ∑ k ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * k - 1) : ℝ) * tanNum (2 * k - 1) * tanNum (2 * (m - k) + 1)

end Audit.A1893s2
