import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s2

noncomputable def paperK (lam x : ℝ) : ℝ :=
  Real.rpow (x * lam + 1) ((x - 1) / x)

noncomputable def paperRatio (lam x : ℝ) : ℝ :=
  paperK lam x / paperK lam (x + 1)

noncomputable def strictLogConcavePaperK (lam : ℝ) : Prop :=
  ∀ (x y t : ℝ), 0 < x → 0 < y → x ≠ y → 0 < t → t < 1 →
    t * Real.log (paperK lam x) + (1 - t) * Real.log (paperK lam y) <
      Real.log (paperK lam (t * x + (1 - t) * y))

noncomputable def claim_1 : Prop :=
  (∀ (lam : ℝ), 0 < lam → strictLogConcavePaperK lam) ∧
  (∀ (lam Delta x : ℝ), 0 < lam → 1 ≤ Delta → 0 < x → x < Delta →
    paperRatio lam x < paperRatio lam Delta)

end Audit.A3837s2
