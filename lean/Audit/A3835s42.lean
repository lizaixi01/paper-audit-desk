import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s42

open scoped Classical in
noncomputable def commonNbrs (n : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)

open scoped Classical in
noncomputable def adjM (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

def lambdaVal (k l : ℤ) (n : ℕ) (μ : ℝ) : ℝ :=
  μ ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) * μ - ((n : ℝ) - 1) * (l : ℝ)

def cMat (n : ℕ) (k l : ℤ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) • A -
    (((n : ℝ) - 1) * (l : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (k l : ℤ), 0 ≤ k → k ≤ l →
    ∀ (G : SimpleGraph (Fin n)),
      (∀ u v : Fin n, u ≠ v → ((commonNbrs n G u v).card : ℤ) ≤ l) →
      (∀ u v : Fin n, G.Adj u v → ((commonNbrs n G u v).card : ℤ) ≤ k) →
      ∀ (μ : ℝ) (x : Fin n → ℝ),
        (adjM n G).mulVec x = μ • x →
        (∀ ν : ℝ, ∀ y : Fin n → ℝ, y ≠ 0 →
          (adjM n G).mulVec y = ν • y → ν ≤ μ) →
        x ≠ 0 →
        (∀ i, 0 ≤ x i) →
        (∀ i, ∑ j, cMat n k l (adjM n G) i j ≤ 0) →
        (cMat n k l (adjM n G)).mulVec x = lambdaVal k l n μ • x ∧
          lambdaVal k l n μ ≤ 0

end Audit.A3835s42
