import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s32

open BigOperators Real

noncomputable def multivariateBell {r : ℕ} (a : Fin r → ℝ) : ℝ :=
  (∏ i, Gamma (a i)) / Gamma (∑ i, a i)

def claim_1 : Prop :=
  ∀ (m n ℓ : ℕ) (lam : ℕ → ℕ → ℝ) (y θ : Fin ℓ → ℝ),
    (∀ i, i < m → ∀ j, j < n → 0 < lam i j) →
    (∀ k, 0 < θ k ∧ θ k < 1) →
    (∑ k, θ k = 1) →
    (∀ k, 0 < y k) →
    let S : ℝ := ∑ k, θ k * y k
    let rowNum : ℝ := ∏ i : Fin m, multivariateBell (fun j : Fin m => lam i j * S)
    let rowDen : ℝ := ∏ k, (∏ i : Fin m, multivariateBell (fun j : Fin m => lam i j * y k)) ^ θ k
    let colNum : ℝ := ∏ j : Fin n, multivariateBell (fun i : Fin m => lam i j * S)
    let colDen : ℝ := ∏ k, (∏ j : Fin n, multivariateBell (fun i : Fin m => lam i j * y k)) ^ θ k
    let e : ℝ := 2 * (m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)
    let rhs : ℝ :=
      ((∏ k, y k ^ (e * θ k)) / (∑ k, (θ k * y k) ^ e)) *
        (∏ i : Fin m, (∑ j : Fin n, lam i j) / ∏ j : Fin n, lam i j) *
        (∏ j : Fin n, (∑ i : Fin m, lam i j) / ∏ i : Fin m, lam i j) *
        (∏ k, ((∏ i : Fin m, (∏ j : Fin n, lam i j) / ∑ j : Fin n, lam i j) *
              (∏ j : Fin n, (∏ i : Fin m, lam i j) / ∑ i : Fin m, lam i j)) ^ θ k)
    (rowNum / rowDen) * (colNum / colDen) ≥ rhs

end Audit.A3235s32
