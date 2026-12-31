import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s61

noncomputable def modeCount (N_l : ℕ) : ℕ := N_l - 1

noncomputable def fScalar (N_l : ℕ) (s τ a : ℝ) : ℝ :=
  -((s - a ^ (N_l - 1)) * a ^ (N_l - 2) / τ)

noncomputable def hScalar (N_l : ℕ) (τ a : ℝ) : ℝ :=
  a ^ (2 * N_l - 4) / τ

noncomputable def gScalar (N_l : ℕ) (s τ a : ℝ) : ℝ :=
  2 * a ^ (2 * N_l - 4) / τ - s * a ^ (N_l - 3) / τ

noncomputable def lambda1Scalar (N_l : ℕ) (s τ a : ℝ) : ℝ :=
  hScalar N_l τ a + ((N_l : ℝ) - 2) * gScalar N_l s τ a

noncomputable def hessian (N_l : ℕ) (s τ a : ℝ) :
    Matrix (Fin (modeCount N_l)) (Fin (modeCount N_l)) ℝ :=
  fun i j => if i = j then hScalar N_l τ a else gScalar N_l s τ a

noncomputable def matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * v j

noncomputable def constVec (n : ℕ) (c : ℝ) : Fin n → ℝ :=
  fun _ => c

noncomputable def scaleVec {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => c * v i

noncomputable def subVec {n : ℕ} (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => u i - v i

noncomputable def claim_1 : Prop :=
  ∀ (N_l : ℕ) (t : ℕ) (s τ x : ℝ),
    3 ≤ N_l →
    0 ≤ s →
    0 < τ →
    lambda1Scalar N_l s τ x ≠ 0 →
    Matrix.det (hessian N_l s τ x) ≠ 0 →
    let n := modeCount N_l
    let f := fScalar N_l s τ x
    let lam := lambda1Scalar N_l s τ x
    let xNext := x - f / lam
    let hmat := hessian N_l s τ x
    let invMat := hmat⁻¹
    (constVec n xNext =
      subVec (constVec n x) (matVec invMat (constVec n f))) ∧
    (constVec n xNext =
      subVec (constVec n x)
        (scaleVec f (matVec invMat (constVec n (1 : ℝ))))) ∧
    (xNext = x - f / lam)

end Audit.A10265s61
