import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3908s11

open scoped Matrix


noncomputable def paperA (N p : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  fun i j => if i = j then 2 else if Nat.dist i.val j.val = 1 then -1 else 0

noncomputable def paperBk (N p k : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  fun i j =>
    if i = j ∧ (i.val + 1 = (k - 1) * p + 1 ∨ i.val + 1 = k * p + 1) then 1
    else if i = j ∧ (k - 1) * p + 1 < i.val + 1 ∧ i.val + 1 < k * p + 1 then 2
    else if Nat.dist i.val j.val = 1 ∧ (k - 1) * p + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ k * p + 1 ∧
        (k - 1) * p + 1 ≤ j.val + 1 ∧ j.val + 1 ≤ k * p + 1 then -1
    else 0

noncomputable def paperE (N p a : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  fun i j => if i.val + 1 = a ∧ j.val + 1 = a then 1 else 0

noncomputable def paperAk (N p k : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  if k = 1 then paperBk N p k + paperE N p 1
  else if k = N then paperBk N p k + paperE N p (N * p + 1)
  else paperBk N p k

noncomputable def paperBvec (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if i.val + 1 = 1 then 1 else 0

noncomputable def paperTildeW (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if i.val + 1 ≤ p + 1 then 1 else 0

noncomputable def paperWStar (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => 1 - ((i.val + 1 : ℕ) : ℝ) / ((N * p + 2 : ℕ) : ℝ)

noncomputable def paperNorm2 {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i, (v i) ^ 2)

noncomputable def paperDot {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ i, u i * v i

noncomputable def paperF (N p : ℕ) (μ : ℝ) (w : Fin (N * p + 1) → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) *
      (paperDot w ((paperA N p) *ᵥ w) - 2 * paperDot (paperBvec N p) w) +
    μ / 2 * (∑ i, (w i) ^ 2)

def claim_1 : Prop :=
  ∀ (N p : ℕ) (μ : ℝ), 1 < p → 1 < N → 0 < μ →
    (∀ k : ℕ, 1 ≤ k → k ≤ N →
      Matrix.PosSemidef (paperAk N p k) ∧
        ∀ v : Fin (N * p + 1) → ℝ,
          paperNorm2 ((paperAk N p k) *ᵥ v) ≤ 4 * paperNorm2 v) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ N - 1 → Matrix.rank (paperAk N p k) = p) ∧
    Matrix.rank (paperAk N p 1) = p + 1 ∧
    Matrix.rank (paperAk N p N) = p + 1 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∃ Xk : Matrix (Fin (Matrix.rank (paperAk N p k))) (Fin (N * p + 1)) ℝ,
        paperAk N p k = (Matrix.transpose Xk) * Xk ∧
        ∀ (r : Fin (Matrix.rank (paperAk N p k))) (c : Fin (N * p + 1)),
          c.val < (k - 1) * p ∨ k * p < c.val → Xk r c = 0 ∧
        (k = 1 →
          (paperAk N p k) *ᵥ (paperTildeW N p) =
            ((Matrix.transpose Xk) * Xk) *ᵥ (paperTildeW N p) ∧
          (paperAk N p k) *ᵥ (paperTildeW N p) = paperBvec N p)) ∧
    (∃ X : Matrix (Fin (N * p + 2)) (Fin (N * p + 1)) ℝ,
      paperA N p = ∑ k ∈ Finset.Icc 1 N, paperAk N p k ∧
      paperA N p = (Matrix.transpose X) * X) ∧
    paperWStar N p = (paperA N p)⁻¹ *ᵥ (paperBvec N p) ∧
    (∀ i : Fin (N * p + 1),
      paperWStar N p i = 1 - ((i.val + 1 : ℕ) : ℝ) / ((N * p + 2 : ℕ) : ℝ)) ∧
    (∀ w : Fin (N * p + 1) → ℝ,
      paperF N p μ (paperWStar N p) ≤ paperF N p μ w) ∧
    (∃ X1 : Matrix (Fin (Matrix.rank (paperAk N p 1))) (Fin (N * p + 1)) ℝ,
      paperAk N p 1 = (Matrix.transpose X1) * X1 ∧
      (paperAk N p 1) *ᵥ (paperTildeW N p) =
        ((Matrix.transpose X1) * X1) *ᵥ (paperTildeW N p) ∧
      ((Matrix.transpose X1) * X1) *ᵥ (paperTildeW N p) = paperBvec N p)

end Audit.A3908s11
