import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s56

def signedAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if G.Adj i j then σ i j else 0)

def IsSigning {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v, G.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
    (∀ u v, G.Adj u v → σ u v = σ v u)

def HasRealEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = μ • v

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n → Fin n → ℝ),
    IsSigning G σ →
    (∃ u v, G.Adj u v) →
    ∃ μ ν : ℝ, 0 < μ ∧ ν < 0 ∧
      HasRealEigenvalue (signedAdj G σ) μ ∧
      HasRealEigenvalue (signedAdj G σ) ν

end Audit.A3636s56
