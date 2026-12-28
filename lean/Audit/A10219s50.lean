import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s50

noncomputable def rowSpanRank {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : m => M i)))

def claim_1 : Prop :=
  ∀ (r p q : ℕ) (M11 : Matrix (Fin r) (Fin r) ℝ)
    (M12 : Matrix (Fin r) (Fin q) ℝ)
    (M21 : Matrix (Fin p) (Fin r) ℝ)
    (M22 : Matrix (Fin p) (Fin q) ℝ),
    IsUnit M11 →
    rowSpanRank (Matrix.fromBlocks M11 M12 M21 M22) = r →
    M22 = M21 * M11⁻¹ * M12

end Audit.A10219s50
