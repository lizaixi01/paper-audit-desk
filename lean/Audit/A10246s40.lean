import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s40

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i, u i * v i

def matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, A i j * v j

def quadratic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dot x (matVec H x)

def isSymmetricMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, H i j = H j i

def isPositiveDefiniteMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 → 0 < quadratic H v

def liesOnPlane {n : ℕ} (b x : Fin n → ℝ) (c : ℝ) : Prop :=
  c + dot b x = 0

def isPlaneMinimizer {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (c : ℝ) (xstar : Fin n → ℝ) : Prop :=
  liesOnPlane b xstar c ∧
    ∀ y : Fin n → ℝ, liesOnPlane b y c → quadratic H xstar ≤ quadratic H y

def claim_1 : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℝ) (c δ : ℝ)
      (H : Matrix (Fin n) (Fin n) ℝ),
    0 < δ →
    isSymmetricMatrix H →
    isPositiveDefiniteMatrix H →
    (let s : ℝ := dot b (matVec (H⁻¹) b);
     let xstar : Fin n → ℝ := (c / s) • (matVec (H⁻¹) b);
     isPlaneMinimizer H b c xstar ∧ quadratic H xstar = c ^ 2 / s)

end Audit.A10246s40
