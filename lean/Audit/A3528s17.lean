import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s17

structure DistanceRegularGraph (n d : ℕ) where
  adj : Matrix (Fin n) (Fin n) ℂ
  distMat : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ
  idempotent : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ
  theta : Fin (d + 1) → ℝ
  intersectionNumber : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℕ
  Pentry : Fin (d + 1) → Fin (d + 1) → ℝ
  Qentry : Fin (d + 1) → Fin (d + 1) → ℝ
  distMat_zero : distMat 0 = 1
  adj_class : ∀ h : 1 ≤ d, distMat ⟨1, by omega⟩ = adj
  adj_symmetric : Matrix.transpose adj = adj
  distMat_entry01 : ∀ i x y, distMat i x y = 0 ∨ distMat i x y = 1
  distMat_symmetric : ∀ i, Matrix.transpose (distMat i) = distMat i
  distMat_sum : ∑ i : Fin (d + 1), distMat i = fun _ _ => (1 : ℂ)
  distMat_schur_disjoint : ∀ i j x y, i ≠ j → distMat i x y * distMat j x y = 0
  distMat_product : ∀ i j : Fin (d + 1),
    distMat i * distMat j =
      ∑ k : Fin (d + 1), (intersectionNumber i j k : ℂ) • distMat k
  idempotent_product : ∀ i j : Fin (d + 1),
    idempotent i * idempotent j = if i = j then idempotent i else 0
  idempotent_symmetric : ∀ i, Matrix.transpose (idempotent i) = idempotent i
  idempotent_sum : ∑ i : Fin (d + 1), idempotent i = 1
  adj_decomposition : adj = ∑ r : Fin (d + 1), (theta r : ℂ) • idempotent r
  theta_descending : ∀ i j : Fin (d + 1), i < j → theta j < theta i
  class_eigenmatrix_expansion : ∀ i : Fin (d + 1),
    distMat i = ∑ j : Fin (d + 1), (Pentry j i : ℂ) • idempotent j
  idempotent_dual_expansion : ∀ j : Fin (d + 1),
    idempotent j =
      ((n : ℂ)⁻¹) • ∑ i : Fin (d + 1), (Qentry i j : ℂ) • distMat i

noncomputable def walkOperator {n d : ℕ} (G : DistanceRegularGraph n d) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ r : Fin (d + 1),
    Complex.exp (Complex.I * (t : ℂ) * (G.theta r : ℂ)) • G.idempotent r

noncomputable def mixingMatrix {n d : ℕ} (G : DistanceRegularGraph n d) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    walkOperator G t i j * star (walkOperator G t i j)

noncomputable def claim_1 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (G : DistanceRegularGraph n d) (t : ℝ), 0 ≤ t →
    ∀ ell : Fin (d + 1),
    mixingMatrix G t * G.idempotent ell =
      (∑ k : Fin (d + 1),
        (1 / (n : ℂ) ^ 2) *
          (∑ r : Fin (d + 1),
            Complex.exp (Complex.I * (t : ℂ) * (G.theta r : ℂ)) *
              (G.Qentry k r : ℂ)) *
          (∑ j : Fin (d + 1),
            star (Complex.exp (Complex.I * (t : ℂ) * (G.theta j : ℂ))) *
              (G.Qentry k j : ℂ)) *
          (G.Pentry ell k : ℂ)) • G.idempotent ell

end Audit.A3528s17
