import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s8

open scoped BigOperators Classical

noncomputable def frobeniusNorm {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n1, ∑ j : Fin n2, (X i j) ^ 2)

noncomputable def operatorNorm {n1 n2 : ℕ}
    (A : Matrix (Fin n1) (Fin n2) ℝ → Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sSup { y : ℝ | ∃ X : Matrix (Fin n1) (Fin n2) ℝ,
    frobeniusNorm X ≤ 1 ∧ y = frobeniusNorm (A X) }

noncomputable def projectionMatrix {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def maxRowSquaredNorm {n r : ℕ} (u : Fin r → Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin n => ∑ k : Fin r, (u k i) ^ 2))

noncomputable def coherence {n r : ℕ} (u : Fin r → Fin n → ℝ) : ℝ :=
  ((n : ℝ) / (r : ℝ)) * maxRowSquaredNorm u

def orthonormalFamily {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r, (∑ i : Fin n, u k i * u l i) = if k = l then 1 else 0

noncomputable def mask {n1 n2 : ℕ} (δ : Fin n1 × Fin n2 → Bool)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if δ (i, j) = true then X i j else 0

noncomputable def projectionT {n1 n2 : ℕ}
    (PU : Matrix (Fin n1) (Fin n1) ℝ)
    (PV : Matrix (Fin n2) (Fin n2) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  PU * X + X * PV - PU * X * PV

noncomputable def sampledProjectedOperator {n1 n2 : ℕ}
    (PU : Matrix (Fin n1) (Fin n1) ℝ)
    (PV : Matrix (Fin n2) (Fin n2) ℝ)
    (δ : Fin n1 × Fin n2 → Bool) (p : ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  projectionT PU PV (mask δ (projectionT PU PV X)) -
    (p • (projectionT PU PV X))

noncomputable def bernoulliP (n1 n2 m : ℕ) : ℝ :=
  (m : ℝ) / ((n1 : ℝ) * (n2 : ℝ))

noncomputable def trueCount {n1 n2 : ℕ}
    (δ : Fin n1 × Fin n2 → Bool) : ℕ :=
  (Finset.univ.filter (fun x : Fin n1 × Fin n2 => δ x = true)).card

noncomputable def bernoulliProbability (n1 n2 : ℕ) (p : ℝ)
    (E : (Fin n1 × Fin n2 → Bool) → Prop) : ℝ :=
  ∑ δ : Fin n1 × Fin n2 → Bool,
    if E δ then
      p ^ (trueCount δ) * (1 - p) ^ (n1 * n2 - trueCount δ)
    else 0

noncomputable def maxDim (n1 n2 : ℕ) : ℕ := max n1 n2

noncomputable def radiusExpression (CR μ0 β : ℝ) (n r m : ℕ) : ℝ :=
  CR * Real.sqrt (μ0 * (n : ℝ) * (r : ℝ) * (β * Real.log (n : ℝ)) / (m : ℝ))

def claim_1 : Prop :=
  ∃ CR : ℝ, 0 < CR ∧
    ∀ (β : ℝ), 1 < β →
    ∀ (n1 n2 r m : ℕ), 0 < n1 → 0 < n2 → 0 < r → 0 < m → m ≤ n1 * n2 →
    ∀ (μ0 : ℝ), 0 < μ0 →
    ∀ (u : Fin r → Fin n1 → ℝ), ∀ (v : Fin r → Fin n2 → ℝ),
      orthonormalFamily u → orthonormalFamily v →
      max (coherence u) (coherence v) ≤ μ0 →
      let n : ℕ := maxDim n1 n2;
      let p : ℝ := bernoulliP n1 n2 m;
      let R : ℝ := radiusExpression CR μ0 β n r m;
      R < 1 →
      1 - 3 * Real.rpow (n : ℝ) (-β) ≤
        bernoulliProbability n1 n2 p
          (fun δ => p⁻¹ * operatorNorm
            (sampledProjectedOperator (projectionMatrix u) (projectionMatrix v) δ p) ≤ R)

end Audit.A10219s8
