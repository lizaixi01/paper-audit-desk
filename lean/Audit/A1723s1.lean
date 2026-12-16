import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1723s1

open MeasureTheory intervalIntegral Finset

noncomputable def prodFactor (n : ℕ) (a : ℕ → ℚ) (t : ℝ) : ℝ :=
  (t - (a 1 : ℝ) / (n : ℝ)) * ∏ i ∈ Finset.Icc 2 (n - 1), (t - (a i : ℝ))

noncomputable def qPoly (n : ℕ) (a : ℕ → ℚ) (t : ℝ) : ℝ :=
  (n : ℝ) * prodFactor n a t

noncomputable def pPoly (n : ℕ) (a : ℕ → ℚ) (b : ℝ) (x : ℝ) : ℝ :=
  b + ∫ t in (0 : ℝ)..x, qPoly n a t

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ a : ℕ → ℚ, 2 ≤ n →
    (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n - 1 → a i < a j) →
    1 ≤ n - 2 →
    pPoly n a 0 (a (n - 1) : ℝ) - pPoly n a 0 (a (n - 2) : ℝ)
      = ∫ t in (a (n - 1) : ℝ)..(a (n - 2) : ℝ), prodFactor n a t ∧
    (∫ t in (a (n - 1) : ℝ)..(a (n - 2) : ℝ), prodFactor n a t) ≠ 0

end Audit.A1723s1
