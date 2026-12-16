import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s4

noncomputable def shufflingP (n q s : ℕ) : ℝ :=
  ((s : ℝ) - (q : ℝ) / (n : ℝ)) / ((q : ℝ) - (q : ℝ) / (n : ℝ))

noncomputable def uncodedShufflingRate (q s : ℕ) : ℝ :=
  (q : ℝ) * (1 - (s : ℝ) / (q : ℝ))

noncomputable def codedShufflingRate (n q s : ℕ) : ℝ :=
  (q : ℝ) / ((n : ℝ) * shufflingP n q s) ^ 2 *
    ((1 - shufflingP n q s) ^ (n + 1)
      + ((n : ℝ) - 1) * shufflingP n q s * (1 - shufflingP n q s)
      - (1 - shufflingP n q s) ^ 2)

noncomputable def codedShufflingTransmissionRate (n q s : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 n,
    (n.choose i : ℝ) * ((q : ℝ) / (n : ℝ)) * (((i : ℝ) - 1) / (n : ℝ)) *
      shufflingP n q s ^ (i - 2) * (1 - shufflingP n q s) ^ (n - (i - 1))

def claim_1 : Prop :=
  ∀ (n q s : ℕ), n ∣ q → 0 < q →
    (q : ℝ) / (n : ℝ) ≤ (s : ℝ) → s ≤ q →
    (shufflingP n q s ≠ 0 →
      codedShufflingTransmissionRate n q s = codedShufflingRate n q s) ∧
    codedShufflingTransmissionRate n q s ≤ uncodedShufflingRate q s

end Audit.A3608s4
