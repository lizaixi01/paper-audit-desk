import Mathlib.Basic.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1980

noncomputable def dot {n : Nat} (a b : Fin n → ℝ) : ℝ := ∑ i, a i*b i

def claim_1 : Prop :=
  ∀ (n m : Nat) (v : Fin m → Fin n → ℝ) (a : ℝ),
    a^2 < 1 →
    (∀ i, dot (v i) (v i) = 1) →
    (∀ i j, i ≠ j → (dot (v i) (v j))^2 = a^2) →
    m ≤ Nat.choose (n+1) 2

end Audit.A1980
