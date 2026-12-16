import Mathlib.Analysis.Convex.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s1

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

-- 将偏度界乘以标准差的三次方。方差为零时只断言三阶绝对中心矩为零。
def skewBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (C : ℝ) : Prop :=
  let Y := fun ω => Z ω - (∫ u, Z u ∂P)
  let V := ∫ ω, (Y ω) ^ 2 ∂P
  Integrable Z P ∧ Integrable (fun ω => (Y ω) ^ 2) P ∧
  Integrable (fun ω => |Y ω| ^ 3) P ∧
  (∫ ω, |Y ω| ^ 3 ∂P) ≤ C * (Real.sqrt V) ^ 3

noncomputable def vectorVar {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (G : Fin d → Ω → ℝ) : ℝ :=
  ∫ ω, (∑ k : Fin d, (G k ω - (∫ u, G k u ∂P)) ^ 2) ∂P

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
      vectorVar P G = ((d : ℝ) - 1) * distSq w w₀ + (d : ℝ) * (σ : ℝ) ^ 2 ∧
      ∀ k : Fin d, skewBound P (G k) 480

end Audit.A4535s1
