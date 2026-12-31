import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s34

def matrixOneNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : NNReal :=
  Finset.univ.sup fun j : Fin n => ∑ i : Fin n, Real.toNNReal (|A i j|)

def inducedTransition {n m : ℕ}
    (Pmat : Fin n → Fin m → Fin n → ℝ)
    (policy : Fin n → Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun next prev => ∑ a : Fin m, Pmat prev a next * policy prev a

def claim_1 : Prop :=
  ∀ (n m : ℕ) (gamma : ℝ)
    (Pmat : Fin n → Fin m → Fin n → ℝ)
    (pi' : Fin n → Fin m → ℝ),
    0 ≤ gamma →
    gamma < 1 →
    (∀ (s : Fin n) (a : Fin m) (s' : Fin n),
      0 ≤ Pmat s a s') →
    (∀ (s : Fin n) (a : Fin m),
      ∑ s' : Fin n, Pmat s a s' = 1) →
    (∀ (s : Fin n) (a : Fin m), 0 ≤ pi' s a) →
    (∀ s : Fin n, ∑ a : Fin m, pi' s a = 1) →
    let Ppi := inducedTransition Pmat pi'
    let S := ∑' t : ℕ, gamma ^ t * (matrixOneNorm Ppi : ℝ) ^ t
    (matrixOneNorm
        (((1 : Matrix (Fin n) (Fin n) ℝ) - gamma • Ppi)⁻¹) : ℝ) ≤ S ∧
      S = (1 - gamma)⁻¹

end Audit.A10246s34
