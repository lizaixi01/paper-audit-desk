import Mathlib

set_option autoImplicit false

namespace Audit.A2552s1

def completeBiregularAdjMatrix (c d : ℕ) : Matrix (Fin d ⊕ Fin c) (Fin d ⊕ Fin c) ℝ :=
  Matrix.of fun u v =>
    match u, v with
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => 1
    | _, _ => 0

def claim_1 : Prop :=
  ∀ (c d : ℕ) (lam : ℝ),
    Module.End.HasEigenvalue (completeBiregularAdjMatrix c d).mulVecLin lam →
    lam ≠ Real.sqrt ((c : ℝ) * (d : ℝ)) →
    lam ≠ -Real.sqrt ((c : ℝ) * (d : ℝ)) →
    lam = 0

end Audit.A2552s1
