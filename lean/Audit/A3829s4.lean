import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s4

def claim_1 : Prop :=
  ∀ (State Action : Type) (policy nu behavior : State → Action → ℝ),
    ∀ (alpha : ℝ), 0 < alpha →
      ∀ (learned exact : Nat → State → Action → ℝ),
        (∀ (k : Nat), 0 < k → ∀ (s : State),
          (∑' a : Action, policy s a * learned k s a) ≤
            (∑' a : Action, policy s a * exact k s a)) →
          ∀ (s : State) (a : Action), nu s a = behavior s a

end Audit.A3829s4
