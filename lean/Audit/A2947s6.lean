import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s6

def claimLambda {α : Type*} [LinearOrder α] (w : List α) (i : Fin w.length) : List α :=
  ((w.take (i.val)).reverse).takeWhile (fun y => decide (w.get i < y))

def claimRho {α : Type*} [LinearOrder α] (w : List α) (i : Fin w.length) : List α :=
  (w.drop (i.val + 1)).takeWhile (fun y => decide (w.get i < y))

def claimAndre {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  List.Nodup w ∧
    (∀ (i : Fin w.length) (a : α),
      a ∈ claimLambda w i →
        ∃ b, b ∈ claimRho w i ∧ a ≤ b)

def claimPerm (n : ℕ) (w : List ℕ) : Prop :=
  w.length = n ∧ List.Nodup w ∧
    (∀ a, a ∈ w → 1 ≤ a ∧ a ≤ n)

def claim_1 : Prop :=
  ∀ (n : ℕ) (w L R : List ℕ),
    1 ≤ n →
    claimPerm n w →
    w.getLast? = some n →
    w = L ++ [1] ++ R →
    (claimAndre w ↔ (claimAndre L ∧ claimAndre R))

end Audit.A2947s6
