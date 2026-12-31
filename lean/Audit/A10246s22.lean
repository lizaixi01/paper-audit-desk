import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s22

def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin n => x i * y i)

def matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i : Fin n => Finset.univ.sum (fun j : Fin n => A i j * x j)

def IsSymPosDef {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, H i j = H j i) ∧
  (∀ x : Fin n → ℝ, x ≠ 0 →
    0 < Finset.univ.sum (fun i : Fin n =>
      Finset.univ.sum (fun j : Fin n => x i * H i j * x j)))

def claim_1 : Prop :=
  ∀ (n : ℕ) (theta_k b : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (delta : ℝ),
    delta > 0 →
    IsSymPosDef H →
    ∃ theta_star : Fin n → ℝ,
      theta_star =
        theta_k -
          ((Real.sqrt (2 * delta / dot b (matVec (H⁻¹) b))) •
            (matVec (H⁻¹) b))

end Audit.A10246s22
