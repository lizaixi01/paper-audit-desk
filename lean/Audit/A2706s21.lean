import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s21

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (n : Nat) (hn : 0 < n)
    (hK : Fintype.card K = 2 ^ n)
    (α : K) (hα : orderOf α = 2 ^ n - 1)
    (a i : ZMod (2 ^ n - 1))
    (ha : a ≠ 0),
    ∃ U : Submodule (ZMod 2) K,
      Module.rank (ZMod 2) U = 2 ∧
      U = Submodule.span (ZMod 2)
        {(0 : K), α ^ (i.val : Nat), α ^ ((a + i).val : Nat),
          α ^ (i.val : Nat) + α ^ ((a + i).val : Nat)}

end Audit.A2706s21
