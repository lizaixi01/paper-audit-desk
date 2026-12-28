import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s71

open scoped Classical

noncomputable def singularValue (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  if h : (Matrix.transpose A * A).IsHermitian then
    Real.sqrt (h.eigenvalues i)
  else
    0

noncomputable def spectralNorm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (Set.range (singularValue n A))

noncomputable def schattenNorm (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.rpow
    (∑ i : Fin n, Real.rpow (singularValue n A i) q)
    (1 / q)

def claim_1 : Prop :=
  ∀ (n : ℕ) (q : ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
    0 < n →
    1 ≤ q →
    Real.log (n : ℝ) ≤ q →
    spectralNorm n X ≤ schattenNorm n q X ∧
      schattenNorm n q X ≤ Real.exp 1 * spectralNorm n X

end Audit.A10219s71
