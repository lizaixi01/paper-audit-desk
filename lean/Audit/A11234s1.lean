import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11234s1

open Finset Matrix
open scoped Matrix

abbrev Rect171 (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ
variable {a b : ℕ}

noncomputable def nuc171 (L : Rect171 a b) : ℝ :=
  ∑ j, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues j)

noncomputable def cost171 (w : ℝ) (L S : Rect171 a b) : ℝ :=
  nuc171 L + w * ∑ i, ∑ j, |S i j|

def incoh171 (L : Rect171 a b) (μ : ℝ) : Prop :=
  ∃ (r : ℕ) (U : Rect171 a r) (V : Rect171 b r) (σ : Fin r → ℝ),
    L.rank = r ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ j, 0 < σ j) ∧
    L = U * diagonal σ * Vᵀ ∧
    (∀ i, (∑ j, U i j ^ 2) ≤ μ*r/a) ∧
    (∀ i, (∑ j, V i j ^ 2) ≤ μ*r/b) ∧
    (∀ i j, |(U * Vᵀ) i j| ≤ Real.sqrt (μ*r/((a:ℝ)*b)))

def mask171 (S : Rect171 a b) (Ω : Finset (Fin a × Fin b)) : Rect171 a b :=
  Matrix.of fun i j => if (i,j) ∈ Ω then S i j else 0

def exact171 (w : ℝ) (L S : Rect171 a b) : Prop :=
  ∀ H : Rect171 a b, H ≠ 0 → cost171 w L S < cost171 w (L+H) (S-H)

noncomputable def prob171 (w : ℝ) (m : ℕ) (L S : Rect171 a b) : ℝ := by
  classical
  let sample := (Finset.univ : Finset (Fin a × Fin b)).powersetCard m
  exact ((sample.filter fun Ω => exact171 w L (mask171 S Ω)).card : ℝ) / sample.card

def claim_1 : Prop :=
  ∃ c ρr ρs : ℝ, 0 < c ∧ 0 < ρr ∧ 0 < ρs ∧
    ∀ a b : ℕ, 0 < a → 0 < b → 2 ≤ max a b →
    ∀ (μ : ℝ) (m : ℕ) (L S : Rect171 a b), 0 < μ → m ≤ a*b → incoh171 L μ →
      (L.rank : ℝ) ≤ ρr * (min a b : ℕ) * μ⁻¹ * ((Real.log (max a b : ℕ))^2)⁻¹ →
      (m : ℝ) ≤ ρs * a * b →
        1 - c / (max a b : ℕ)^10 ≤ prob171 (1 / Real.sqrt (max a b : ℕ)) m L S

end Audit.A11234s1
