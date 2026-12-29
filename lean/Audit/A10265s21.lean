import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s21

noncomputable def inputCorrelation (P N1 : ℕ) (x : Fin P → Fin N1 → ℝ) :
    Matrix (Fin N1) (Fin N1) ℝ :=
  fun i j => (Finset.univ : Finset (Fin P)).sum (fun μ : Fin P => x μ i * x μ j)

noncomputable def inputOutputCorrelation (P N1 N3 : ℕ)
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  fun i j => (Finset.univ : Finset (Fin P)).sum (fun μ : Fin P => y μ i * x μ j)

def IsOrthogonalMatrix (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q * Matrix.transpose Q = (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    Matrix.transpose Q * Q = (1 : Matrix (Fin n) (Fin n) ℝ)

noncomputable def singularDiagonal (N3 N1 : ℕ) (s : Fin N1 → ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  fun i j => if i.val = j.val then s j else (0 : ℝ)

def HasOrderedSVD (N3 N1 : ℕ) (M : Matrix (Fin N3) (Fin N1) ℝ)
    (s : Fin N1 → ℝ) : Prop :=
  (∀ α β : Fin N1, α.val ≤ β.val → s β ≤ s α) ∧
    (∀ α : Fin N1, (0 : ℝ) ≤ s α) ∧
      ∃ (U : Matrix (Fin N3) (Fin N3) ℝ) (V : Matrix (Fin N1) (Fin N1) ℝ),
        IsOrthogonalMatrix N3 U ∧ IsOrthogonalMatrix N1 V ∧
          M = U * singularDiagonal N3 N1 s * Matrix.transpose V

noncomputable def elapsedTimeBetween (τ s u0 uf : ℝ) : ℝ :=
  (τ / (2 * s)) * Real.log ((uf * (s - u0)) / (u0 * (s - uf)))

noncomputable def elapsedTime (τ s ε : ℝ) : ℝ :=
  elapsedTimeBetween τ s ε (s - ε)

def claim_1 : Prop :=
  ∀ (P N1 N2 N3 : ℕ) (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ)
    (s : Fin N1 → ℝ) (τ : ℝ),
    (0 < P) → (0 < N1) → (0 < N2) → (0 < N3) →
    inputCorrelation P N1 x = (1 : Matrix (Fin N1) (Fin N1) ℝ) →
    HasOrderedSVD N3 N1 (inputOutputCorrelation P N1 N3 x y) s →
    0 < τ →
    ((∀ α : Fin N1, α.val < N2 → 0 < s α →
        Filter.Tendsto
          (fun ε : ℝ =>
            elapsedTime τ (s α) ε / ((τ / s α) * Real.log (s α / ε)))
          (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) (s α / 2)))
          (nhds (1 : ℝ))) ∧
      (∀ α β : Fin N1, α.val < N2 → β.val < N2 →
        0 < s β → s β < s α →
          (∃ δ : ℝ, 0 < δ ∧ δ ≤ s β / 2 ∧
            ∀ ε : ℝ, 0 < ε → ε < δ →
              elapsedTime τ (s α) ε < elapsedTime τ (s β) ε) ∧
          Filter.Tendsto
            (fun ε : ℝ =>
              elapsedTime τ (s α) ε / elapsedTime τ (s β) ε)
            (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) (s β / 2)))
            (nhds (s β / s α))))

end Audit.A10265s21
