import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4267s2

open scoped Classical

/-- Normal vector field Y(x) = ∧_{k=1}^{d-1} ∂_k Σ(x) in ℝ^d, defined via signed minors. -/
noncomputable def normalVec {d : ℕ} (S : (Fin (d - 1) → ℝ) → (Fin d → ℝ))
    (x : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  fun m =>
    Matrix.det (fun i r : Fin d =>
      if h : r.val < d - 1 then
        fderiv ℝ S x (Pi.single ⟨r.val, h⟩ (1 : ℝ)) i
      else
        if i = m then 1 else 0)

/-- Extension operator E g(ξ) = ∫_U g(x) exp(i * ξ · S(x)) dx. -/
noncomputable def extOp {d : ℕ} (U : Set (Fin (d - 1) → ℝ))
    (S : (Fin (d - 1) → ℝ) → (Fin d → ℝ))
    (g : (Fin (d - 1) → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ x in U, g x * Complex.exp (Complex.I * ((∑ m : Fin d, ξ m * S x m : ℝ) : ℂ))

/-- C^2 smoothness bound ‖S‖_{C^2(U)} ≤ A on a compact neighborhood U of 0. -/
def SmoothBound {d : ℕ} (A : ℝ) (U : Set (Fin (d - 1) → ℝ))
    (S : (Fin (d - 1) → ℝ) → (Fin d → ℝ)) : Prop :=
  ContDiff ℝ 2 S ∧
    ∀ x ∈ U, ‖S x‖ ≤ A ∧ ‖fderiv ℝ S x‖ ≤ A ∧ ‖fderiv ℝ (fderiv ℝ S) x‖ ≤ A

/-- Theorem 1.16 of arXiv:math/0509262v1 (Near-optimal multilinear restriction):
For d ≥ 2, A, ν > 0, ε > 0, q ≥ 2d/(d - 1), and p > 1 with p' = p/(p - 1) ≤ ((d - 1)/d) * q,
there exists C > 0 depending only on A, ν, ε, d, p, q such that for all smooth compact
hypersurface parametrizations Σ_j : U_j → ℝ^d satisfying transversality
det(Y_1(x^(1)), ..., Y_d(x^(d))) ≥ ν and ‖Σ_j‖_{C^2(U_j)} ≤ A, for all R ≥ 1 and all
g_j ∈ L^p(U_j),
‖∏_{j=1}^d E_j g_j‖_{L^{q/d}(B(0, R))} ≤ C * R^ε * ∏_{j=1}^d ‖g_j‖_{L^p(U_j)}. -/
def claim_1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (A ν ε p q : ℝ), 0 < A → 0 < ν → 0 < ε →
      1 < p → (2 * (d : ℝ)) / ((d : ℝ) - 1) ≤ q →
      p / (p - 1) ≤ (((d : ℝ) - 1) / (d : ℝ)) * q →
      ∃ C : ℝ, 0 < C ∧
        ∀ (U : Fin d → Set (Fin (d - 1) → ℝ))
          (S : Fin d → (Fin (d - 1) → ℝ) → (Fin d → ℝ)),
          (∀ j : Fin d, IsCompact (U j) ∧ U j ∈ nhds (0 : Fin (d - 1) → ℝ)) →
          (∀ j : Fin d, SmoothBound A (U j) (S j)) →
          (∀ x : Fin d → (Fin (d - 1) → ℝ), (∀ j : Fin d, x j ∈ U j) →
            ν ≤ Matrix.det (fun i j : Fin d => normalVec (S j) (x j) i)) →
          ∀ (R : ℝ), 1 ≤ R →
            ∀ (g : Fin d → (Fin (d - 1) → ℝ) → ℂ),
              (∀ j : Fin d, MeasureTheory.MemLp (g j) (ENNReal.ofReal p)
                (MeasureTheory.volume.restrict (U j))) →
              MeasureTheory.eLpNorm
                (fun ξ : Fin d → ℝ => ∏ j : Fin d, extOp (U j) (S j) (g j) ξ)
                (ENNReal.ofReal (q / (d : ℝ)))
                (MeasureTheory.volume.restrict
                  {ξ : Fin d → ℝ | Real.sqrt (∑ m : Fin d, (ξ m) ^ 2) < R}) ≤
                ENNReal.ofReal (C * R ^ ε) *
                  ∏ j : Fin d,
                    MeasureTheory.eLpNorm (g j) (ENNReal.ofReal p)
                      (MeasureTheory.volume.restrict (U j))

end Audit.A4267s2
