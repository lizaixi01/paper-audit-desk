import Mathlib

set_option autoImplicit false

namespace Audit.A1723s1

noncomputable def prodFac (n : ℕ) (a : ℕ → ℚ) (t : ℝ) : ℝ :=
  (t - (a 1 : ℝ) / (n : ℝ)) * ∏ i ∈ Finset.Icc 2 (n - 1), (t - (a i : ℝ))

noncomputable def Pa0 (n : ℕ) (a : ℕ → ℚ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (n : ℝ) * prodFac n a t

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (a : ℕ → ℚ),
      (∀ i, 1 ≤ i → i < n - 1 → a i < a (i + 1)) →
      Pa0 n a (a (n - 1) : ℝ) - Pa0 n a (a (n - 2) : ℝ) =
        ∫ t in (a (n - 1) : ℝ)..(a (n - 2) : ℝ), prodFac n a t ∧
      (∫ t in (a (n - 1) : ℝ)..(a (n - 2) : ℝ), prodFac n a t) ≠ 0

end Audit.A1723s1
