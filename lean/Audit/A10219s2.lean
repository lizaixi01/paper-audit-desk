import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s2

noncomputable def nuclearNorm {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  let hH : (X.transpose * X).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  ∑ k : Fin n2, Real.sqrt (hH.eigenvalues k)

noncomputable def matToLin {n1 n2 : ℕ} (M : Matrix (Fin n1) (Fin n2) ℝ) :
    EuclideanSpace ℝ (Fin n2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n1) :=
  (WithLp.linearEquiv 2 ℝ (Fin n1 → ℝ)).symm.toLinearMap.comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n2 → ℝ)).toLinearMap)

noncomputable def subspaceCoherence (d : ℕ) [NeZero d]
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  letI : CompleteSpace U := FiniteDimensional.complete ℝ U
  let r : ℕ := Module.finrank ℝ U
  ((d : ℝ) / (r : ℝ)) *
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin d =>
        ‖(U.orthogonalProjection (EuclideanSpace.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ ^ 2)

def IsMatrixSVD {n1 n2 r : ℕ} (M : Matrix (Fin n1) (Fin n2) ℝ)
    (sigma : Fin r → ℝ) (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) : Prop :=
  (∀ k, 0 < sigma k) ∧
  (∀ k l, dotProduct (u k) (u l) = if k = l then 1 else 0) ∧
  (∀ k l, dotProduct (v k) (v l) = if k = l then 1 else 0) ∧
  M = ∑ k : Fin r, sigma k • Matrix.of (fun i j => u k i * v k j)

open Classical in
noncomputable def uniformRecoveryProb {n1 n2 : ℕ} (m : ℕ)
    (M : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  let allOm := Finset.powersetCard m (Finset.univ : Finset (Fin n1 × Fin n2))
  let good := allOm.filter (fun Om =>
    ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
      (∀ p ∈ Om, X p.1 p.2 = M p.1 p.2) →
      nuclearNorm X ≤ nuclearNorm M →
      X = M)
  (good.card : ℝ) / (allOm.card : ℝ)

def claim_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n1 n2 r m : ℕ) [NeZero n1] [NeZero n2]
      (M : Matrix (Fin n1) (Fin n2) ℝ) (mu0 mu1 beta : ℝ),
      M.rank = r →
      m ≤ n1 * n2 →
      0 < mu0 →
      1 ≤ mu1 →
      2 < beta →
      (∃ (sigma : Fin r → ℝ) (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
        IsMatrixSVD M sigma u v ∧
        let U : Submodule ℝ (EuclideanSpace ℝ (Fin n1)) := LinearMap.range (matToLin M)
        let V : Submodule ℝ (EuclideanSpace ℝ (Fin n2)) := LinearMap.range (matToLin M.transpose)
        max (subspaceCoherence n1 U) (subspaceCoherence n2 V) ≤ mu0 ∧
        ∀ i : Fin n1, ∀ j : Fin n2,
          |∑ k : Fin r, u k i * v k j| ≤
            mu1 * Real.sqrt ((r : ℝ) / ((n1 : ℝ) * (n2 : ℝ)))) →
      let n : ℝ := max (n1 : ℝ) (n2 : ℝ)
      (((m : ℝ) ≥ C * max (mu1 ^ 2) (max (mu0 ^ (1 / 2 : ℝ) * mu1) (mu0 * n ^ (1 / 4 : ℝ))) *
          n * (r : ℝ) * (beta * Real.log n) →
        uniformRecoveryProb m M ≥ 1 - c * n ^ (-beta)) ∧
       ((r : ℝ) ≤ mu0⁻¹ * n ^ (1 / 5 : ℝ) →
        (m : ℝ) ≥ C * mu0 * n ^ (6 / 5 : ℝ) * (r : ℝ) * (beta * Real.log n) →
        uniformRecoveryProb m M ≥ 1 - c * n ^ (-beta)))

end Audit.A10219s2
