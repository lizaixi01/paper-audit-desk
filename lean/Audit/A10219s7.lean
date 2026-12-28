import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s7

open scoped BigOperators

noncomputable def singularValues {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : Multiset ℝ :=
  (Matrix.charpoly (Matrix.transpose A * A)).roots.map Real.sqrt

noncomputable def spectralNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ | t ∈ singularValues A }

noncomputable def nuclearNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (singularValues A).sum

def matInner {m n : ℕ}
    (W H : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, W i j * H i j

noncomputable def claim_1 : Prop :=
  ∀ m n : ℕ,
    (∀ W H : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ,
      matInner W H ≤ spectralNorm W * nuclearNorm H) ∧
    (∀ H : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ,
      ∃ W : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ,
        spectralNorm W = 1 ∧
          matInner W H = spectralNorm W * nuclearNorm H)

end Audit.A10219s7
