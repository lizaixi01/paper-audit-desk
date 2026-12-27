import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3895s3

def IsDAGBinary {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i : Fin d, ¬ Relation.TransGen (fun j k : Fin d => B j k ≠ 0) i i

noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ),
    (∀ i j : Fin d, B i j = 0 ∨ B i j = 1) →
      (IsDAGBinary B ↔ Matrix.trace (NormedSpace.exp B) = (d : ℝ))

end Audit.A3895s3
