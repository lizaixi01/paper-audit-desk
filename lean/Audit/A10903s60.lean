import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s60

def frobSq {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, (A i j) ^ 2

def matInner {I J : Type} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, A i j * B i j

noncomputable def WOf (m r : ℕ)
    (L : Matrix (Fin m) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ)
    (θ : Fin r → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  L * Matrix.diagonal θ * Matrix.transpose R

noncomputable def oWOf (m r : ℕ)
    (U : Matrix (Fin m) (Fin r) ℝ)
    (L : Matrix (Fin m) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ)
    (θ : Fin r → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  U * R *
      (Matrix.diagonal (fun a => Real.cos (θ a)) -
        (1 : Matrix (Fin r) (Fin r) ℝ)) *
      Matrix.transpose R +
    L * Matrix.diagonal (fun a => Real.sin (θ a)) * Matrix.transpose R

noncomputable def hWOf (m r : ℕ)
    (U : Matrix (Fin m) (Fin r) ℝ)
    (L : Matrix (Fin m) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ)
    (θ : Fin r → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  - (U * R *
      (Matrix.diagonal θ *
        Matrix.diagonal (fun a => Real.sin (θ a))) *
      Matrix.transpose R) +
    L *
      (Matrix.diagonal θ *
        Matrix.diagonal (fun a => Real.cos (θ a))) *
      Matrix.transpose R

noncomputable def claim_1 : Prop :=
  ∀ (m n r : ℕ), 0 < n → n ≤ m → 0 < r →
    ∀ (U : Matrix (Fin m) (Fin r) ℝ)
      (L : Matrix (Fin m) (Fin r) ℝ)
      (R : Matrix (Fin r) (Fin r) ℝ)
      (θ : Fin r → ℝ),
      Matrix.transpose U * U =
        (m : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) →
      Matrix.transpose L * L =
        (m : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) →
      Matrix.transpose R * R =
        (1 : Matrix (Fin r) (Fin r) ℝ) →
      Matrix.transpose L * U =
        (0 : Matrix (Fin r) (Fin r) ℝ) →
      Matrix.transpose (WOf m r L R θ) * U =
        (0 : Matrix (Fin r) (Fin r) ℝ) →
      (∀ a : Fin r, 0 ≤ θ a) →
      (frobSq (hWOf m r U L R θ) = frobSq (WOf m r L R θ) ∧
        frobSq (WOf m r L R θ) =
          (m : ℝ) * ∑ a : Fin r, (θ a) ^ 2) ∧
      frobSq (oWOf m r U L R θ) =
        (m : ℝ) * ∑ a : Fin r,
          (2 * Real.sin (θ a / 2)) ^ 2 ∧
      matInner (hWOf m r U L R θ) (oWOf m r U L R θ) =
        (m : ℝ) * ∑ a : Fin r, θ a * Real.sin (θ a) ∧
      matInner (hWOf m r U L R θ) (WOf m r L R θ) =
        (m : ℝ) * ∑ a : Fin r, (θ a) ^ 2 * Real.cos (θ a)

end Audit.A10903s60
