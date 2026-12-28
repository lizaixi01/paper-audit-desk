import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s61

noncomputable def mcFrobNorm {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n1, ∑ j : Fin n2, (X i j) ^ 2)

noncomputable def mcProjCol {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.transpose U

noncomputable def mcProjT {n1 n2 r : ℕ} (U : Matrix (Fin n1) (Fin r) ℝ)
    (V : Matrix (Fin n2) (Fin r) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  (mcProjCol U) * X + X * (mcProjCol V) -
    ((mcProjCol U) * X) * (mcProjCol V)

noncomputable def mcMask {n1 n2 : ℕ} (Ω : Finset (Fin n1 × Fin n2))
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  Matrix.of (fun i j => if (i, j) ∈ Ω then X i j else 0)

noncomputable def mcE {n1 n2 r : ℕ} (U : Matrix (Fin n1) (Fin r) ℝ)
    (V : Matrix (Fin n2) (Fin r) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  U * Matrix.transpose V

noncomputable def mcAOT {n1 n2 r : ℕ} (Ω : Finset (Fin n1 × Fin n2))
    (U : Matrix (Fin n1) (Fin r) ℝ)
    (V : Matrix (Fin n2) (Fin r) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  mcMask Ω (mcProjT U V X)

noncomputable def mcAstarAOT {n1 n2 r : ℕ} (Ω : Finset (Fin n1 × Fin n2))
    (U : Matrix (Fin n1) (Fin r) ℝ)
    (V : Matrix (Fin n2) (Fin r) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  mcProjT U V (mcMask Ω (mcProjT U V X))

noncomputable def mcFeasible {n1 n2 r : ℕ} (Ω : Finset (Fin n1 × Fin n2))
    (U : Matrix (Fin n1) (Fin r) ℝ)
    (V : Matrix (Fin n2) (Fin r) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  mcProjT U V (mcMask Ω X) = mcE U V

noncomputable def mcMinimizes {n1 n2 r : ℕ} (Ω : Finset (Fin n1 × Fin n2))
    (U : Matrix (Fin n1) (Fin r) ℝ)
    (V : Matrix (Fin n2) (Fin r) ℝ)
    (Y : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  mcFeasible Ω U V Y ∧
    ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
      mcFeasible Ω U V X → mcFrobNorm Y ≤ mcFrobNorm X

noncomputable def mcIsTheMinimizer {n1 n2 r : ℕ} (Ω : Finset (Fin n1 × Fin n2))
    (U : Matrix (Fin n1) (Fin r) ℝ)
    (V : Matrix (Fin n2) (Fin r) ℝ)
    (Y : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  mcMinimizes Ω U V Y ∧
    ∀ Z : Matrix (Fin n1) (Fin n2) ℝ,
      mcMinimizes Ω U V Z → Z = Y

noncomputable def mcFullRankOnT {n1 n2 r : ℕ} (Ω : Finset (Fin n1 × Fin n2))
    (U : Matrix (Fin n1) (Fin r) ℝ)
    (V : Matrix (Fin n2) (Fin r) ℝ) : Prop :=
  ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
    mcProjT U V X = X → mcAstarAOT Ω U V X = 0 → X = 0

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ), 0 < n1 → 0 < n2 →
    ∀ (Ω : Finset (Fin n1 × Fin n2))
      (U : Matrix (Fin n1) (Fin r) ℝ)
      (V : Matrix (Fin n2) (Fin r) ℝ),
      Matrix.transpose U * U = 1 →
      Matrix.transpose V * V = 1 →
      mcFullRankOnT Ω U V →
      ∃ F : Matrix (Fin n1) (Fin n2) ℝ,
        mcProjT U V F = F ∧
        mcAstarAOT Ω U V F = mcE U V ∧
        (∀ G : Matrix (Fin n1) (Fin n2) ℝ,
          mcProjT U V G = G →
          mcAstarAOT Ω U V G = mcE U V → G = F) ∧
        mcIsTheMinimizer Ω U V (mcAOT Ω U V F)

end Audit.A10219s61
