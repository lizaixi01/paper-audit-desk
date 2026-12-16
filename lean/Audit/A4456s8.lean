import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4456s8

noncomputable def PaperCoverDim {Y : Type*} [MetricSpace Y] (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
    ∃ s : Finset Y,
      (∀ y : Y, ∃ x ∈ s, dist y x ≤ r) ∧
      (s.card : ℝ) ≤ C * r ^ (-d)

def claim_1 : Prop :=
  ∀ (Y : Type*) [MetricSpace Y] (d b r₀ : ℝ),
    PaperCoverDim (Y := Y) d → b < d → 0 < r₀ →
    ∃ r : ℝ, 0 < r ∧ r < r₀ ∧
      ∃ s : Finset Y,
        r ^ (-b) ≤ (s.card : ℝ) ∧
        ∀ (x y : Y), x ∈ s → y ∈ s → x ≠ y → 2 * r ≤ dist x y

end Audit.A4456s8
