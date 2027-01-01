import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s37

def dot {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

noncomputable def matVec {n : Nat} (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, H i j * x j

noncomputable def invMatVec {n : Nat} (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, (H⁻¹) i j * x j

def SymPos {n : Nat} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, H i j = H j i) ∧
  (∀ x : Fin n → ℝ, x ≠ 0 → 0 < dot x (matVec H x))

def claim_1 : Prop :=
  ∀ (n : Nat) (g b : Fin n → ℝ) (c delta : ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (lam nu : ℝ),
    SymPos H →
    delta > 0 →
    (∃ x0 : Fin n → ℝ, dot b x0 + c < 0 ∧ dot x0 (matVec H x0) < delta) →
    0 < lam →
    0 ≤ nu →
    let q : ℝ := dot g (invMatVec H g)
    let r : ℝ := dot g (invMatVec H b)
    let s : ℝ := dot b (invMatVec H b)
    let phi : ℝ → ℝ := fun y : ℝ =>
      -(1 / (2 * lam)) * (q + 2 * y * r + y ^ 2 * s) +
        (y * c - (1 / 2) * lam * delta)
    (∀ y : ℝ, 0 ≤ y → phi y ≤ phi nu) →
    nu = max ((lam * c - r) / s) 0

end Audit.A10246s37
