import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10885s26

def vecNormSq {d : ℕ} (x : Fin d → ℂ) : ℝ :=
  Finset.sum Finset.univ (fun i : Fin d => Complex.normSq (x i))

def matVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    Fin d → ℂ :=
  fun i => Finset.sum Finset.univ (fun j : Fin d => M i j * x j)

def quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : ℂ :=
  Finset.sum Finset.univ
    (fun i : Fin d =>
      star (x i) * Finset.sum Finset.univ (fun j : Fin d => M i j * x j))

noncomputable def lambdaMax {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin d → ℂ, vecNormSq x = 1 ∧ r = Complex.re (quadForm M x)}

noncomputable def spectralNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin d → ℂ,
    vecNormSq x = 1 ∧ r = Real.sqrt (vecNormSq (matVec M x))}

def IsSelfAdjoint {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin d, M j i = star (M i j)

def IsPositiveSemidefinite {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ x : Fin d → ℂ, 0 ≤ Complex.re (quadForm M x)

def PSDLe {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPositiveSemidefinite (B - A)

def sumSquares {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Finset.sum Finset.univ (fun k : Fin n => A k * A k)

noncomputable def expectedMatrix {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (M : Ω → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∫ ω, M ω i j ∂μ

def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω],
  ∀ {n : ℕ},
  ∀ {α : Fin n → Type} [∀ k, MeasurableSpace (α k)],
  ∀ (μ : MeasureTheory.Measure Ω),
  μ Set.univ = 1 →
  ∀ (d : ℕ)
    (Z : (k : Fin n) → Ω → α k)
    (H : ((k : Fin n) → α k) → Matrix (Fin d) (Fin d) ℂ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℂ),
  MeasureTheory.Measure.map (fun ω (k : Fin n) => Z k ω) μ =
    MeasureTheory.Measure.pi
      (fun k : Fin n => MeasureTheory.Measure.map (Z k) μ) →
  (∀ k : Fin n, Measurable (Z k)) →
  (∀ z : ((k : Fin n) → α k), IsSelfAdjoint (H z)) →
  (∀ k : Fin n, IsSelfAdjoint (A k)) →
  (∀ (k : Fin n) (z w : (i : Fin n) → α i),
    (∀ i : Fin n, i ≠ k → w i = z i) →
    PSDLe ((H w - H z) * (H w - H z)) (A k * A k)) →
  (∀ i j : Fin d,
    Measurable (fun ω : Ω => H (fun k : Fin n => Z k ω) i j)) →
  (∀ i j : Fin d,
    MeasureTheory.Integrable
      (fun ω : Ω => H (fun k : Fin n => Z k ω) i j) μ) →
  ∀ t : ℝ, 0 ≤ t →
    ENNReal.toReal
      (μ {ω : Ω |
        lambdaMax
          (H (fun k : Fin n => Z k ω) -
            expectedMatrix μ
              (fun ω : Ω => H (fun k : Fin n => Z k ω))) ≥ t}) ≤
      (d : ℝ) *
        Real.exp (-(t ^ 2) / (8 * spectralNorm (sumSquares A)))

end Audit.A10885s26
