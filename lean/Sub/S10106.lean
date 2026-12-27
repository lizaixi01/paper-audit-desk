import Audit.A10056
import Audit.A10056s1
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10106

theorem solution : Audit.A10056.claim_1 ↔ Audit.A10056s1.claim_1 := by
  constructor
  · intro h F _ _ n C a b ha hb limits strict
    exact h F n C a b ha hb limits strict
  · intro h F _ _ n C a b ha hb limits strict
    exact h F n C a b ha hb limits strict

end Sub.S10106
