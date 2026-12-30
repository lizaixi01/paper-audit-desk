import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s11

def l1Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin p)) (fun i => |v i|)

noncomputable def l2Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (Finset.sum (Finset.univ : Finset (Fin m)) (fun i => (v i) ^ 2))

noncomputable def lInfNorm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  iSup (fun i : Fin p => |v i|)

def residual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (betaTilde : Fin p → ℝ) : Fin n → ℝ :=
  y - Matrix.mulVec X betaTilde

def dantzigFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam_p σ : ℝ) : Set (Fin p → ℝ) :=
  { betaTilde : Fin p → ℝ |
    lInfNorm (Matrix.mulVec (Matrix.conjTranspose X) (residual X y betaTilde)) ≤ lam_p * σ }

def isDantzigSelector {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam_p σ : ℝ) (betaHat : Fin p → ℝ) : Prop :=
  betaHat ∈ dantzigFeasible X y lam_p σ ∧
    ∀ betaTilde : Fin p → ℝ, betaTilde ∈ dantzigFeasible X y lam_p σ →
      l1Norm betaHat ≤ l1Norm betaTilde

def claim_1 : Prop :=
  ∀ (n p : ℕ), 1 ≤ n → 1 ≤ p →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ),
      (∀ j : Fin p, l2Norm (fun i : Fin n => X i j) = 1) →
      ∀ (y : Fin n → ℝ) (lam_p σ : ℝ), 0 < lam_p → 0 ≤ σ →
        ∀ (U : Matrix (Fin n) (Fin n) ℝ),
          Matrix.conjTranspose U * U = 1 →
          let y' : Fin n → ℝ := Matrix.mulVec U y
          let X' : Matrix (Fin n) (Fin p) ℝ := U * X
          (∀ betaHat : Fin p → ℝ,
            isDantzigSelector X' y' lam_p σ betaHat ↔
              isDantzigSelector X y lam_p σ betaHat) ∧
          (dantzigFeasible X' y' lam_p σ = dantzigFeasible X y lam_p σ) ∧
          (∀ betaTilde : Fin p → ℝ,
            Matrix.mulVec (Matrix.transpose X') (Matrix.mulVec X' betaTilde - y') =
              Matrix.mulVec (Matrix.conjTranspose X) (Matrix.mulVec X betaTilde - y))

end Audit.A10232s11
