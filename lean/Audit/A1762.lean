import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde

set_option autoImplicit false

namespace Audit.A1762

open scoped BigOperators

def momentOf {m : Nat} (support weights : Fin m → ℝ) (k : Nat) : ℝ :=
  ∑ j, weights j * (support j)^k

def claim_1 : Prop :=
  ∀ m : Nat, ∀ (support weights otherWeights : Fin m → ℝ), Function.Injective support →
    ((∀ k : Fin m, momentOf support weights k.val = momentOf support otherWeights k.val) ↔
      weights = otherWeights)

end Audit.A1762
