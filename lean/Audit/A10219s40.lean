import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s40

def orthonormalFamily {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r, ∑ i : Fin n, u k i * u l i = if k = l then (1 : ℝ) else 0

noncomputable def coherence {n r : ℕ} (u : Fin r → Fin n → ℝ) : ℝ :=
  ((n : ℝ) / (r : ℝ)) *
    sSup (Set.range (fun i : Fin n => ∑ k : Fin r, u k i * u k i))

def pairEntry {n1 n2 r : ℕ} (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ) (i : Fin n1) (j : Fin n2) : ℝ :=
  ∑ k : Fin r, u k i * v k j

noncomputable def matrixMaxAbs {n1 n2 r : ℕ} (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ) : ℝ :=
  sSup (Set.range (fun p : Fin n1 × Fin n2 => |pairEntry u v p.1 p.2|))

noncomputable def AssumptionA0 {n1 n2 r : ℕ} (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ) (μ0 : ℝ) : Prop :=
  0 < μ0 ∧ max (coherence u) (coherence v) ≤ μ0

noncomputable def AssumptionA1 {n1 n2 r : ℕ} (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ) (μ1 : ℝ) : Prop :=
  0 < μ1 ∧ matrixMaxAbs u v ≤
    μ1 * Real.sqrt ((r : ℝ) / ((n1 : ℝ) * (n2 : ℝ)))

def svdExpansion {n1 n2 r : ℕ} (σ : Fin r → ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => ∑ k : Fin r, σ k * u k i * v k j

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ) (μ0 : ℝ) (σ : Fin r → ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (M : Matrix (Fin n1) (Fin n2) ℝ),
    0 < n1 →
    0 < n2 →
    0 < r →
    orthonormalFamily u →
    orthonormalFamily v →
    (∀ k : Fin r, 0 < σ k) →
    M = svdExpansion σ u v →
    AssumptionA0 u v μ0 →
    AssumptionA1 u v (μ0 * Real.sqrt (r : ℝ))

end Audit.A10219s40
