import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4267s7

open scoped Classical

/-- Hilbert-Schmidt (Frobenius) norm of a real d x d matrix. -/
noncomputable def frobNorm {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ k : Fin d, (B i k) ^ 2)

/-- Distance between PSD square roots: ‖A^{1/2} - M^{1/2}‖_HS ≤ ε. -/
def SqrtClose {d : ℕ} (A M : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : Prop :=
  ∃ S₁ S₂ : Matrix (Fin d) (Fin d) ℝ,
    S₁.PosSemidef ∧ S₁ * S₁ = A ∧
    S₂.PosSemidef ∧ S₂ * S₂ = M ∧
    frobNorm (S₁ - S₂) ≤ ε

/-- Gaussian superposition f(t, x) = ∫ exp(-π ⟨A(x - v t), x - v t⟩) dμ(A, v). -/
noncomputable def gaussianSuperpos {d : ℕ}
    (μ : MeasureTheory.Measure ((Fin d → Fin d → ℝ) × (Fin d → ℝ)))
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ av, Real.exp (-Real.pi * dotProduct (Matrix.mulVec (Matrix.of av.1) (x - t • av.2)) (x - t • av.2)) ∂μ

/-- Proposition 4.1 of arXiv:math/0509262v1 (perturbed Loomis-Whitney monotonicity):
For d, n ≥ 1, PSD real symmetric d x d matrices M_1, ..., M_n, and p ∈ (0, ∞)^n such that
M_* = ∑ p_j M_j is positive definite and M_* >_{pd} M_j for all j, there exist ε₀ > 0 and
C > 0 depending only on p and M_1, ..., M_n such that for all 0 < ε ≤ ε₀, all finite
compactly supported positive Borel measures μ_j supported on {(A, v) : A ≥_{pd} 0,
‖A^{1/2} - M_j^{1/2}‖ ≤ ε}, and all t ≥ 0,
∫ ∏ f_j(t, x)^{p_j} dx ≤ (1 + C * ε) * ∫ ∏ f_j(0, x)^{p_j} dx. -/
def claim_1 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
    ∀ (M : Fin n → Matrix (Fin d) (Fin d) ℝ),
      (∀ j : Fin n, (M j).PosSemidef) →
      ∀ (p : Fin n → ℝ), (∀ j : Fin n, 0 < p j) →
        (∑ j : Fin n, p j • M j).PosDef →
        (∀ j : Fin n, ((∑ i : Fin n, p i • M i) - M j).PosDef) →
        ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            ∀ (μ : Fin n → MeasureTheory.Measure ((Fin d → Fin d → ℝ) × (Fin d → ℝ))),
              (∀ j : Fin n, MeasureTheory.IsFiniteMeasure (μ j)) →
              (∀ j : Fin n, ∃ K : Set ((Fin d → Fin d → ℝ) × (Fin d → ℝ)),
                IsCompact K ∧
                (∀ av ∈ K, (Matrix.of av.1).PosSemidef ∧ SqrtClose (Matrix.of av.1) (M j) ε) ∧
                μ j Kᶜ = 0) →
              ∀ t : ℝ, 0 ≤ t →
                (∫ x : Fin d → ℝ, ∏ j : Fin n, (gaussianSuperpos (μ j) t x) ^ (p j)) ≤
                  (1 + C * ε) *
                    (∫ x : Fin d → ℝ, ∏ j : Fin n, (gaussianSuperpos (μ j) 0 x) ^ (p j))

end Audit.A4267s7
