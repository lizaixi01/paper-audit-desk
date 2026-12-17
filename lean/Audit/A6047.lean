import Mathlib
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6047

open scoped BigOperators ComplexConjugate ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory

abbrev CVec (n : ℕ) := Fin n → ℂ
noncomputable def cip {n} (a z : CVec n) : ℂ := ∑ i, star (a i) * z i
noncomputable def wfNorm {n} (z : CVec n) : ℝ := Real.sqrt (∑ i, Complex.normSq (z i))
noncomputable def wfDist {n} (z x : CVec n) : ℝ :=
  sInf { r : ℝ | ∃ θ : ℝ, r = wfNorm (z - (Complex.exp (θ * Complex.I)) • x) }
noncomputable def wouter {n} (a : CVec n) : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec a (star a)
noncomputable def covY {ι : Type} {n : ℕ} [Fintype ι] (A : ι → CVec n) (y : ι → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (Fintype.card ι : ℂ)) • ∑ r, (y r : ℂ) • wouter (A r)
def IsSpectralInit {ι : Type} {n : ℕ} [Fintype ι] (A : ι → CVec n) (y : ι → ℝ) (z0 : CVec n) : Prop :=
  wfNorm z0 ^ 2 = (1 / (Fintype.card ι : ℝ)) * ∑ r, y r ∧
  ∃ lam : ℝ, lam ∈ spectrum ℝ (covY A y) ∧
    (∀ mu ∈ spectrum ℝ (covY A y), mu ≤ lam) ∧
    covY A y *ᵥ z0 = (lam : ℂ) • z0
noncomputable def wfGrad {ι : Type} {n : ℕ} [Fintype ι] (A : ι → CVec n) (y : ι → ℝ) (z : CVec n) : CVec n :=
  (1 / (Fintype.card ι : ℂ)) • ∑ r, (Complex.normSq (cip (A r) z) - y r : ℝ) • (wouter (A r) *ᵥ z)
noncomputable def wfIter {ι : Type} {n : ℕ} [Fintype ι] (A : ι → CVec n) (y : ι → ℝ) (z0 : CVec n) (μ : ℝ) : ℕ → CVec n
  | 0 => z0
  | τ + 1 => wfIter A y z0 μ τ - ((μ : ℂ) / (((wfNorm z0)^2 : ℝ) : ℂ)) • wfGrad A y (wfIter A y z0 μ τ)

-- 高斯采样
noncomputable def cGauss : Measure ℂ :=
  Measure.map (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    ((gaussianReal 0 (1/2 : ℝ≥0)).prod (gaussianReal 0 (1/2 : ℝ≥0)))
noncomputable def gaussVec (n : ℕ) : Measure (CVec n) := Measure.pi (fun _ : Fin n => cGauss)
noncomputable def gaussSamples (m n : ℕ) : Measure (Fin m → CVec n) := Measure.pi (fun _ : Fin m => gaussVec n)

-- CDP 采样
noncomputable def cdpVec (n : ℕ) (d : CVec n) (k : Fin n) : CVec n :=
  fun t => star (d t) * Complex.exp (-(2 * Real.pi * (k : ℝ) * (t : ℝ) / n) * Complex.I)
noncomputable def cdpSamples (L n : ℕ) (d : Fin L → CVec n) : (Fin L × Fin n) → CVec n :=
  fun r => cdpVec n (d r.1) r.2
def Admissible (μd : Measure ℂ) (M : ℝ) : Prop :=
  μd {z : ℂ | M < ‖z‖} = 0 ∧
  (∫ z, z ∂μd) = 0 ∧
  (∫ z, z^2 ∂μd) = 0 ∧
  (∫ z, (Complex.normSq z)^2 ∂μd) = 2 * (∫ z, Complex.normSq z ∂μd)^2
noncomputable def cdpPatternMeasure (L n : ℕ) (μd : Measure ℂ) : Measure (Fin L → CVec n) :=
  Measure.pi (fun _ : Fin L => Measure.pi (fun _ : Fin n => μd))


-- Theorem 1: Gaussian
def claim_1 : Prop :=
  ∀ (n m : ℕ), 2 ≤ n → 1 ≤ m → ∀ (x : CVec n),
  ∃ (c0 : ℝ), 0 < c0 ∧ ∃ (γ : ℝ), 0 < γ ∧
  (m ≥ c0 * (n : ℝ) * Real.log (n : ℝ) →
    (gaussSamples m n).real { A : Fin m → CVec n |
      let y : Fin m → ℝ := fun r => Complex.normSq (cip (A r) x)
      ∀ z0 : CVec n, IsSpectralInit A y z0 → wfDist z0 x ≤ (1/8 : ℝ) * wfNorm x
    } ≥ 1 - 10 * Real.exp (-(γ * (n : ℝ))) - 8 / (n : ℝ)^2)
  ∧
  (∃ c1 : ℝ, 0 < c1 ∧ ∀ μ : ℝ, μ ≤ c1 / n →
    (gaussSamples m n).real { A : Fin m → CVec n |
      let y := fun r : Fin m => Complex.normSq (cip (A r) x)
      ∀ z0 : CVec n, wfDist z0 x ≤ (1/8 : ℝ) * wfNorm x →
        ∀ τ : ℕ, wfDist (wfIter A y z0 μ τ) x ≤
          (1/8 : ℝ) * Real.rpow (1 - μ/4) ((τ : ℝ)/2) * wfNorm x
    } ≥ 1 - 13 * Real.exp (-(γ * (n : ℝ))) - (m : ℝ) * Real.exp (-(3/2 : ℝ) * m) - 8/(n:ℝ)^2)

-- Theorem 2: CDP
def claim_2 : Prop :=
  ∀ (n L : ℕ), 2 ≤ n → 1 ≤ L → ∀ (x : CVec n),
  ∀ (μd : Measure ℂ) (M : ℝ), Admissible μd M →
  ∃ c0 : ℝ, 0 < c0 ∧ ∃ c1 : ℝ, 0 < c1 ∧
  L ≥ c0 * (Real.log (n : ℝ))^4 →
    (cdpPatternMeasure L n μd).real { d : Fin L → CVec n |
      let A := cdpSamples L n d
      let y := fun r : Fin L × Fin n => Complex.normSq (cip (A r) x)
      ∀ z0 : CVec n, IsSpectralInit A y z0 →
        wfDist z0 x ≤ (1 / (8 * Real.sqrt (n : ℝ))) * wfNorm x
    } ≥ 1 - (4 * L + 2 : ℝ) / (n : ℝ)^3
  ∧
  (∀ μ : ℝ, μ ≤ c1 →
    (cdpPatternMeasure L n μd).real { d : Fin L → CVec n |
      let A := cdpSamples L n d
      let y := fun r : Fin L × Fin n => Complex.normSq (cip (A r) x)
      ∀ z0 : CVec n, wfDist z0 x ≤ (1 / (8 * Real.sqrt (n : ℝ))) * wfNorm x →
        ∀ τ : ℕ, wfDist (wfIter A y z0 μ τ) x ≤
          (1 / (8 * Real.sqrt (n : ℝ))) * Real.rpow (1 - μ/3) ((τ : ℝ)/2) * wfNorm x
    } ≥ 1 - (2 * L + 1 : ℝ) / (n : ℝ)^3 - 1/(n:ℝ)^2)

end Audit.A6047
