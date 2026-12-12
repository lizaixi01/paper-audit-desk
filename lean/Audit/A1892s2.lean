import Mathlib

set_option autoImplicit false

namespace Audit.A1892s2

noncomputable def kStarDegree (n k : ℕ) (i : Fin n) : ℕ :=
  if i.val < k then n - k else k

noncomputable def firstGeneralizedMultiplicativeZagrebIndex (n k : ℕ) (c : ℝ) : ℝ :=
  ∏ i : Fin n, (kStarDegree n k i : ℝ) ^ c

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ), 0 < k → k < n →
    firstGeneralizedMultiplicativeZagrebIndex n k 1 =
      ((n : ℝ) - (k : ℝ)) ^ (k : ℝ) *
        (k : ℝ) ^ ((n : ℝ) - (k : ℝ))

end Audit.A1892s2
