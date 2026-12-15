import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s17

def schurProduct {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => A i j * B i j

def claim_1 : Prop :=
  ∀ (n d : ℕ) (hn : 0 < n)
    (θ : Fin (d + 1) → ℝ)
    (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (ℓ : Fin (d + 1)),
    let U : Matrix (Fin n) (Fin n) ℂ :=
      ∑ r : Fin (d + 1),
        (Complex.exp (Complex.I * (t : ℂ) * (θ r : ℂ))) • E r
    let Ubar : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => star (U i j)
    let M : Matrix (Fin n) (Fin n) ℂ := schurProduct U Ubar
    M * E ℓ =
      (∑ k : Fin (d + 1),
        (1 / (n : ℂ) ^ 2) *
          (∑ r : Fin (d + 1),
            (Complex.exp (Complex.I * (t : ℂ) * (θ r : ℂ))) * Q k r) *
          (∑ j : Fin (d + 1),
            star (Complex.exp (Complex.I * (t : ℂ) * (θ j : ℂ))) * Q k j) *
          P ℓ k) • E ℓ

end Audit.A3528s17
