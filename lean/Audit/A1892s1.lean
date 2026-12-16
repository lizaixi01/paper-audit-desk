import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1892s1

def kStarGraph (n k : Nat) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x.val < k ∨ y.val < k)
  symm := ⟨fun {x y} h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

def kStarDeg (n k : Nat) (i : Fin n) : Nat :=
  (Finset.univ.filter (fun w => w ≠ i ∧ (i.val < k ∨ w.val < k))).card

def claim_1 : Prop :=
  ∀ (n k : Nat), 0 < n → 0 < k → k ≤ n →
    ∀ i : Fin n, 1 ≤ i.val + 1 → i.val + 1 ≤ k →
      kStarDeg n k i = n - k

end Audit.A1892s1
