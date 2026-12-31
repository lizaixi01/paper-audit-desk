import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s13

open scoped Classical

abbrev lqMat (m r : ℕ) := Matrix (Fin m) (Fin r) ℝ

def lqFrame {m r : ℕ} (U : lqMat m r) : Prop :=
  U.transpose * U = (m : ℝ) • (1 : lqMat r r)

def lqRowBound {m r : ℕ} (U : lqMat m r) (μ : ℝ) : Prop :=
  ∀ i, ∑ j, (U i j) ^ 2 ≤ μ * r

-- [REPAIR] The printed points are equivalence classes. For the coordinate
-- dependent term ||S-Σ|| use exactly the representatives fixed at t=1
-- in the proof (TeX 1618-1635), not all their independent right rotations.
-- The cross Gram matrix is positive semidefinite with eigenvalues m cos θᵢ.
-- With C₀ enlarged to at least 1 if needed, each qualifying class has a
-- unique such representative. Arbitrary frames would fail even at X=-U.
def lqLifted {m r : ℕ} (U X : lqMat m r) (θ : Fin r → ℝ) : Prop :=
  lqFrame X ∧ (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) ∧
  ∃ Q : lqMat r r, Q.transpose * Q = 1 ∧
    U.transpose * X =
      (m : ℝ) • (Q * Matrix.diagonal (fun i => Real.cos (θ i)) * Q.transpose)

noncomputable def lqLoss {m n r : ℕ} (E : Finset (Fin m × Fin n))
    (M : lqMat m n) (X : lqMat m r) (Y : lqMat n r) (S : lqMat r r) : ℝ :=
  (∑ p ∈ E, (M p.1 p.2 - (X * S * Y.transpose) p.1 p.2) ^ 2) / 2

-- [REPAIR] X has m and Y has n rows as in 1405-1406 and the objective,
-- resolving the swapped dimensions at 1187-1188.
def lqGood {m n r : ℕ} (U : lqMat m r) (V : lqMat n r) (D : lqMat r r)
    (μ a b α ε δ C₁ C₂ : ℝ) (E : Finset (Fin m × Fin n)) : Prop :=
  ∀ (X : lqMat m r) (Y : lqMat n r) (θ φ : Fin r → ℝ),
    lqLifted U X θ → lqLifted V Y φ →
    lqRowBound X (4 * μ) → lqRowBound Y (4 * μ) →
    let dSq := (∑ i, (θ i) ^ 2) + (∑ i, (φ i) ^ 2)
    Real.sqrt dSq ≤ δ →
    let L := lqLoss E (U * D * V.transpose) X Y
    -- A finite-dimensional least squares minimum exists. No tie-breaking
    -- is specified in 1474-1475, so the bounds apply to all minimizers.
    (∃ S : lqMat r r, ∀ T : lqMat r r, L S ≤ L T) ∧
    ∀ S : lqMat r r, (∀ T : lqMat r r, L S ≤ L T) →
      C₁ * Real.sqrt α * a ^ 2 * dSq +
        C₁ * Real.sqrt α * (∑ i, ∑ j, (S i j - D i j) ^ 2) ≤ L S / (n * ε) ∧
      L S / (n * ε) ≤ C₂ * Real.sqrt α * b ^ 2 * dSq

def claim_1 : Prop :=
  ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
  -- [REPAIR] Use the explicit finite-sample probability of Lemma 6.4 (1459-1473).
  -- In each family, one fixed B bounds the aspect ratio, b, and 1/a (295-296,1144-1146).
  -- Numerical C₀,C₁,C₂ precede this bound. No B-dependent starting index is stated.
  -- Each individual finite instance admits such a B. This reading therefore does
  -- assert uniform constants, not a separate asymptotic bound for each family.
  ∀ B : ℝ, 1 ≤ B →
  ∀ (m n r k : ℕ) (hr : 0 < r), r ≤ n → n ≤ m → k ≤ m * n →
  ∀ (U : lqMat m r) (V : lqMat n r) (σ : Fin r → ℝ) (μ₀ μ₁ a b δ : ℝ),
    lqFrame U → lqFrame V → Antitone σ → 0 < a → (∀ i, a ≤ σ i ∧ σ i ≤ b) →
    -- [REPAIR] A1 uses j in [n] for the rows of V (680-682).
    lqRowBound U μ₀ → lqRowBound V μ₀ →
    (∀ i j, |∑ t, U i t * (σ t / σ ⟨0, hr⟩) * V j t| ≤ μ₁ * Real.sqrt r) →
    let α := (m : ℝ) / n
    α ≤ B → 1 / B ≤ a → b ≤ B →
    let ε := (k : ℝ) / Real.sqrt ((m : ℝ) * n)
    C₀ * μ₀ * Real.sqrt α * r *
      max (Real.log n) (μ₀ * r * Real.sqrt α * (b / a) ^ 4) ≤ ε →
    -- [REPAIR] Read the denominator as C₀ times the upper bound,
    -- as required by the small-radius argument in 1729-1731, 2057-2064.
    -- For negative radii the event is automatic.
    0 ≤ δ → δ ≤ a / (C₀ * b) →
    let Ω := Finset.powersetCard k (Finset.univ : Finset (Fin m × Fin n))
    let G := Ω.filter (lqGood U V (Matrix.diagonal σ) μ₀ a b α ε δ C₁ C₂)
    1 - 1 / (n : ℝ) ^ 4 ≤ (G.card : ℝ) / Ω.card

end Audit.A10903s13
