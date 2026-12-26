import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Units.Equiv

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9807s1

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) [NeZero (q - 1)],
    Fintype.card K = q → Odd q → q % 3 = 2 →
      Equiv.Perm.sign (Equiv.inv Kˣ) = Equiv.Perm.sign (Equiv.neg (ZMod (q-1))) ∧
      Equiv.Perm.sign (Equiv.neg (ZMod (q-1))) = (-1 : ℤˣ)^((q+1)/2)

end Audit.A9807s1
