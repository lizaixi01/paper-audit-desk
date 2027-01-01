import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10881s8

noncomputable def laplaceDensity (mu lam x : ℝ) : ℝ :=
  (1 / (2 * lam)) * Real.exp (- (abs (x - mu) / lam))

noncomputable def klDivergence (P Q : ℝ → ℝ) : ℝ :=
  MeasureTheory.integral MeasureTheory.volume
    (fun x : ℝ => P x * Real.log (P x / Q x))

noncomputable def renyiDivergence (alpha : ℝ) (P Q : ℝ → ℝ) : ℝ :=
  if alpha = 1 then
    klDivergence P Q
  else
    (1 / (alpha - 1)) * Real.log
      (MeasureTheory.integral MeasureTheory.volume
        (fun x : ℝ => Q x * Real.rpow (P x / Q x) alpha))

noncomputable def laplaceStatementRhs (alpha lam : ℝ) : ℝ :=
  (1 / (alpha - 1)) * Real.log
    (((alpha / (2 * alpha - 1)) * Real.exp ((alpha - 1) / lam)) +
      (((alpha - 1) / (2 * alpha - 1)) * Real.exp ((-alpha) / lam)))

def claim_1 : Prop :=
  ∀ alpha lam : ℝ, 1 ≤ alpha → 0 < lam →
    renyiDivergence alpha (laplaceDensity 0 lam) (laplaceDensity 1 lam) =
      laplaceStatementRhs alpha lam

end Audit.A10881s8
