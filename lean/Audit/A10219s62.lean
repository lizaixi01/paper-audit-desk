import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s62

open scoped Classical
open scoped BigOperators

noncomputable def paperNuclearNorm {n1 n2 : ℕ}
    (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  ∑ i : Fin n2,
    Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

def IsFeasible {n1 n2 : ℕ}
    (M X : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2)) : Prop :=
  ∀ (i : Fin n1) (j : Fin n2), (i, j) ∈ Ω → X i j = M i j

noncomputable def IsNuclearMinimizer {n1 n2 : ℕ}
    (M X : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2)) : Prop :=
  IsFeasible M X Ω ∧
    ∀ Y : Matrix (Fin n1) (Fin n2) ℝ,
      IsFeasible M Y Ω → paperNuclearNorm X ≤ paperNuclearNorm Y

noncomputable def ExactRecovery {n1 n2 : ℕ}
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2)) : Prop :=
  IsNuclearMinimizer M M Ω ∧
    ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
      IsNuclearMinimizer M X Ω → X = M

noncomputable def Failure {n1 n2 : ℕ}
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2)) : Prop :=
  ¬ ExactRecovery M Ω

noncomputable def failureIndicator {n1 n2 : ℕ}
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2)) : ℝ :=
  if Failure M Ω then (1 : ℝ) else (0 : ℝ)

noncomputable def paperP (n1 n2 m : ℕ) : ℝ :=
  (m : ℝ) / ((n1 * n2 : ℕ) : ℝ)

noncomputable def bernoulliWeight (p : ℝ) (N k : ℕ) : ℝ :=
  p ^ k * (1 - p) ^ (N - k)

noncomputable def uniformFailureProb (n1 n2 m : ℕ)
    (M : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  (∑ Ω : Finset (Fin n1 × Fin n2),
      if Ω.card = m then failureIndicator M Ω else (0 : ℝ)) /
    (Nat.choose (n1 * n2) m : ℝ)

noncomputable def bernoulliFailureProb (n1 n2 m : ℕ)
    (M : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  ∑ Ω : Finset (Fin n1 × Fin n2),
    failureIndicator M Ω *
      bernoulliWeight (paperP n1 n2 m) (n1 * n2) Ω.card

def claim_1 : Prop :=
  ∀ (n1 n2 m : ℕ),
    0 < n1 → 0 < n2 → m ≤ n1 * n2 →
      ∀ M : Matrix (Fin n1) (Fin n2) ℝ,
        uniformFailureProb n1 n2 m M ≤
          2 * bernoulliFailureProb n1 n2 m M

end Audit.A10219s62
