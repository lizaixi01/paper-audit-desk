import Mathlib.Analysis.Convex.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s2

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

abbrev Param (d : ℕ) := Fin d → ℝ

noncomputable def distSq {d : ℕ} (w w₀ : Param d) : ℝ :=
  ∑ j : Fin d, (w j - w₀ j) ^ 2

-- 附录 A.1 给出的 (y - xᵀw)² / 2 对 w 的梯度坐标。
noncomputable def gradCoord {d : ℕ} (w w₀ : Param d) (k : Fin d)
    (x : Param d) (ξ : ℝ) : ℝ :=
  let y := (∑ j : Fin d, x j * w₀ j) + ξ
  x k * ((∑ j : Fin d, x j * w j) - y)

noncomputable def fairSign : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

-- 对 v > 0，|t| v < 1 等价于 |t| < 1/v。v = 0 时对所有 t 检查。
def subExponential {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (v : ℝ) : Prop :=
  Integrable Z P ∧ ∀ t : ℝ, |t| * v < 1 →
    let M := fun ω => Real.exp (t * (Z ω - (∫ u, Z u ∂P)))
    Integrable M P ∧ (∫ ω, M ω ∂P) ≤ Real.exp (v ^ 2 * t ^ 2 / 2)

def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d →
  ∀ (W : Set (Param d)), Convex ℝ W → IsCompact W →
  ∀ w₀ ∈ W, ∀ (σ : ℝ≥0),
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Param d) (ξ : Ω → ℝ),
    iIndepFun (fun (j : Fin d) (ω : Ω) => X ω j) P →
    (∀ j : Fin d, HasLaw (fun ω => X ω j) fairSign P) →
    HasLaw ξ (gaussianReal 0 (σ ^ 2)) P →
    IndepFun ξ X P →
    ∀ w ∈ W,
      let G := fun (k : Fin d) (ω : Ω) => gradCoord w w₀ k (X ω) (ξ ω)
      ∀ k : Fin d, subExponential P (G k) (Real.sqrt ((σ : ℝ) ^ 2 + distSq w w₀))

end Audit.A4535s2
