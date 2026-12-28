import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s1

open scoped BigOperators

noncomputable def SymmMat (d : ℕ) :=
  {A : Matrix (Fin d) (Fin d) ℝ // Matrix.transpose A = A}

noncomputable def IsPositiveSemidefinite {d : ℕ} (A : SymmMat d) : Prop :=
  ∀ x : Fin d → ℝ,
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, x i * (A.1) i j * x j

noncomputable def mixedDiscriminant {d : ℕ}
    (A : Fin d → SymmMat d) : ℝ :=
  ∑ σ : Equiv.Perm (Fin d),
    Matrix.det (fun (i : Fin d) (j : Fin d) => (A (σ i)).1 i j)

noncomputable def HR {k : ℕ} (P : Fin k → SymmMat (k + 2))
    (η1 η2 : SymmMat (k + 2)) : ℝ :=
  mixedDiscriminant (Fin.cons η1 (Fin.cons η2 P))

noncomputable def HasExactlyOnePositiveEigenvalue {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ a : ℝ,
    0 < a ∧
      (Matrix.charpoly M).eval a = 0 ∧
      (Matrix.charpoly M).derivative.eval a ≠ 0 ∧
      ∀ r : ℝ, 0 < r → (Matrix.charpoly M).eval r = 0 → r = a

noncomputable def claim_1 : Prop :=
  ∀ (k : ℕ) (P : Fin k → SymmMat (k + 2)),
    (∀ i : Fin k, IsPositiveSemidefinite (P i)) →
      (∃ η1 η2 : SymmMat (k + 2), HR P η1 η2 ≠ 0) →
        ∀ (m : ℕ)
          (b : Fin m → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
          (hsym : ∀ i : Fin m, Matrix.transpose (b i) = b i),
          LinearIndependent ℝ b →
            (∀ A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ,
              Matrix.transpose A = A →
                ∃ c : Fin m → ℝ,
                  ∑ i : Fin m, c i • b i = A) →
              ∀ M : Matrix (Fin m) (Fin m) ℝ,
                (∀ i j : Fin m,
                  M i j = HR P ⟨b i, hsym i⟩ ⟨b j, hsym j⟩) →
                  HasExactlyOnePositiveEigenvalue M

end Audit.A3515s1
