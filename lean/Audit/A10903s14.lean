import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s14

open scoped Matrix ContDiff Classical

abbrev CompletionMat (d r : ℕ) := Matrix (Fin d) (Fin r) ℝ

def normalizedFrame {d r : ℕ} (A : CompletionMat d r) : Prop :=
  Aᵀ * A = (d : ℝ) • (1 : CompletionMat r r)

noncomputable def frameRowSq {d r : ℕ} (A : CompletionMat d r) (i : Fin d) : ℝ :=
  ∑ j, (A i j) ^ 2

def rowBound {d r : ℕ} (μ : ℝ) (A : CompletionMat d r) : Prop :=
  ∀ i, frameRowSq A i ≤ μ * r

noncomputable def framePairing {d r : ℕ} (A B : CompletionMat d r) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

noncomputable def angleSq {d r : ℕ} (A B : CompletionMat d r) : ℝ :=
  let T := (d : ℝ)⁻¹ • (Aᵀ * B)
  let evals := (Matrix.isHermitian_conjTranspose_mul_self T).eigenvalues
  ∑ j, (Real.arccos (Real.sqrt (evals j))) ^ 2

noncomputable def framePenalty {d r : ℕ} (μ : ℝ) (A : CompletionMat d r) : ℝ :=
  ∑ i : Fin d,
    let z := frameRowSq A i / (3 * μ * r)
    if z ≤ 1 then 0 else Real.exp ((z - 1) ^ 2) - 1

-- Section 6.3 fixes ρ = nε at the definition of the regularized objective.
noncomputable def completionCost {m n r : ℕ} (M : CompletionMat m n)
    (E : Finset (Fin m × Fin n)) (μ ε : ℝ)
    (X : CompletionMat m r) (Y : CompletionMat n r) : ℝ :=
  (⨅ S : CompletionMat r r,
    (1 / 2 : ℝ) * ∑ p ∈ E, (M p.1 p.2 - (X * S * Yᵀ) p.1 p.2) ^ 2) +
  (n : ℝ) * ε * (framePenalty μ X + framePenalty μ Y)

def frameCurve {d r : ℕ} (X W : CompletionMat d r) (x : ℝ → CompletionMat d r) : Prop :=
  x 0 = X ∧ Wᵀ * X = 0 ∧
  (∀ i j, HasDerivAt (fun t => x t i j) (W i j) 0) ∧
  ∃ h : ℝ, 0 < h ∧ (∀ t ∈ Set.Ioo (-h) h, normalizedFrame (x t)) ∧
    ∀ i j, ContDiffOn ℝ ∞ (fun t => x t i j) (Set.Ioo (-h) h)

-- Use the defining expansion of §6.2, including its O(t²) remainder.
def pairGradient {m n r : ℕ} (f : CompletionMat m r → CompletionMat n r → ℝ)
    (X : CompletionMat m r) (Y : CompletionMat n r)
    (P : CompletionMat m r) (Q : CompletionMat n r) : Prop :=
  Pᵀ * X = 0 ∧ Qᵀ * Y = 0 ∧
  ∀ W Z x y, frameCurve X W x → frameCurve Y Z y →
    ∃ b h : ℝ, 0 < b ∧ 0 < h ∧ ∀ t : ℝ, |t| < h →
      |f (x t) (y t) - f X Y - (framePairing P W + framePairing Q Z) * t| ≤ b * t ^ 2

-- [REPAIR] Keep X with m rows and Y with n as in the objective and tangent
-- space, resolving the swapped dimensions in lines 1187–1188.
def gradientEvent {m n r : ℕ} (U : CompletionMat m r) (V : CompletionMat n r)
    (σ : Fin r → ℝ) (μ ε δ lo C : ℝ) (E : Finset (Fin m × Fin n)) : Prop :=
  let M := U * Matrix.diagonal σ * Vᵀ
  ∀ (X : CompletionMat m r) (Y : CompletionMat n r),
    normalizedFrame X → normalizedFrame Y → rowBound (4 * μ) X → rowBound (4 * μ) Y →
    let d2 := angleSq X U + angleSq Y V
    Real.sqrt d2 ≤ δ →
    ∃ P Q, pairGradient (completionCost M E μ ε) X Y P Q ∧
      C * n * ε ^ 2 * lo ^ 4 * d2 ≤ framePairing P P + framePairing Q Q

def claim_1 : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
  ∀ (m n r k : ℕ), 0 < n → n ≤ m → ∀ hr : 0 < r, r ≤ n → k ≤ m * n →
  ∀ (U : CompletionMat m r) (V : CompletionMat n r) (σ : Fin r → ℝ)
    (μ₀ μ₁ lo hi δ : ℝ),
    normalizedFrame U → normalizedFrame V → Antitone σ → 0 < lo →
    (∀ j, lo ≤ σ j ∧ σ j ≤ hi) →
    -- [REPAIR] A1's second row index ranges over the n rows of V as in §6.3.
    rowBound μ₀ U → rowBound μ₀ V →
    (∀ i j, |∑ a, U i a * (σ a / σ ⟨0, hr⟩) * V j a| ≤ μ₁ * Real.sqrt r) →
    let α := (m : ℝ) / n
    let ε := (k : ℝ) / Real.sqrt ((m : ℝ) * n)
    C₀ * μ₀ * r * Real.sqrt α * (hi / lo) ^ 2 *
      max (Real.log n) (μ₀ * r * Real.sqrt α * (hi / lo) ^ 4) ≤ ε →
    -- [REPAIR] The small radius in §8, especially the estimate at lines 2131–2138,
    -- uses both C₀ and the upper singular value bound in the denominator.
    δ ≤ lo / (C₀ * hi) →
    let samples := Finset.powersetCard k (Finset.univ : Finset (Fin m × Fin n))
    let good := samples.filter (gradientEvent U V σ μ₀ ε δ lo C)
    1 - 1 / (n : ℝ) ^ 4 ≤ (good.card : ℝ) / samples.card

end Audit.A10903s14
