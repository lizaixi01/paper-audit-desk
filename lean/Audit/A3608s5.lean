import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s5

noncomputable def shufflingP (n q s : ℕ) : ℝ :=
  ((s : ℝ) - (q : ℝ) / (n : ℝ)) / ((q : ℝ) - (q : ℝ) / (n : ℝ))

noncomputable def rateUncoded (q s : ℕ) : ℝ :=
  (q : ℝ) * (1 - (s : ℝ) / (q : ℝ))

noncomputable def rateCoded (n q s : ℕ) : ℝ :=
  if (s : ℝ) = (q : ℝ) / (n : ℝ) then
    (q : ℝ) * (1 - (s : ℝ) / (q : ℝ)) * (1 / (1 + (n : ℝ) * (s : ℝ) / (q : ℝ)))
  else
    let p := shufflingP n q s
    (q : ℝ) / ((n : ℝ) * p) ^ 2 *
      ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2)

def claim_1 : Prop :=
  ∀ (n q s : ℕ), 0 < n → 0 < q → n ∣ q →
    (q : ℝ) / (n : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (q : ℝ) →
    (s : ℝ) = (q : ℝ) / (n : ℝ) →
    rateCoded n q s = rateUncoded q s / 2

end Audit.A3608s5
