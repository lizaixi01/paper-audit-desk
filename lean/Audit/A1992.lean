import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Audit.A1992

def claim_1 : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
  (∀ i j, M i j = M j i) → M*M=0 → M.mulVec (fun _ => 1)=0

end Audit.A1992
