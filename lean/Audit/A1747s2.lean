import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1747s2

def crossedAdj (n : Nat) (u v : Fin (2 * (3 * n + 1))) : Prop :=
  (u.val / (3 * n + 1) = v.val / (3 * n + 1) ∧
    (u.val % (3 * n + 1) + 1 = v.val % (3 * n + 1) ∨
      v.val % (3 * n + 1) + 1 = u.val % (3 * n + 1))) ∨
  (¬ u.val / (3 * n + 1) = v.val / (3 * n + 1) ∧
    (u.val % (3 * n + 1) + 1 = v.val % (3 * n + 1) ∨
      v.val % (3 * n + 1) + 1 = u.val % (3 * n + 1) ∨
      (u.val % (3 * n + 1) = v.val % (3 * n + 1) ∧
        u.val % (3 * n + 1) % 3 = 0)))

inductive CrossedWalk (n : Nat) : Fin (2 * (3 * n + 1)) → Fin (2 * (3 * n + 1)) → Nat → Prop where
  | refl (v : Fin (2 * (3 * n + 1))) : CrossedWalk n v v 0
  | step {u v w : Fin (2 * (3 * n + 1))} {k : Nat} :
      crossedAdj n u v → CrossedWalk n v w k → CrossedWalk n u w (k + 1)

noncomputable def crossedDistance (n : Nat) (u v : Fin (2 * (3 * n + 1))) : Nat := by
  classical
  exact if h : ∃ k, CrossedWalk n u v k then Nat.find h else 0

noncomputable def wienerIndex (n : Nat) : Nat :=
  ∑ i : Fin (2 * (3 * n + 1)), ∑ j : Fin (2 * (3 * n + 1)),
    if i < j then crossedDistance n i j else 0

def claim_1 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    wienerIndex n = 1 + 10 * n + 21 * n ^ 2 + 18 * n ^ 3

end Audit.A1747s2
