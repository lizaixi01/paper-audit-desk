import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s41

def dotR {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

def matVecR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

def quadR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dotR x (matVecR A x)

def symmR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, A i j = A j i

def posDefR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadR A x

def claim_1 : Prop :=
  ∀ (n : ℕ) (g b y : Fin n → ℝ) (c δ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    δ > 0 →
    symmR H →
    posDefR H →
    matVecR H y = b →
    let s : ℝ := dotR b y
    let xstar : Fin n → ℝ := fun i => (c / s) * y i
    ((∃ x : Fin n → ℝ, c + dotR b x = 0 ∧ quadR H x ≤ δ) ↔
        c ^ 2 / s - δ ≤ 0) ∧
      (c + dotR b xstar = 0 ∧
        (∀ x : Fin n → ℝ,
          c + dotR b x = 0 → quadR H xstar ≤ quadR H x)) ∧
      quadR H xstar = c ^ 2 / s

end Audit.A10246s41
