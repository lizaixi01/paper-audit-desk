import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s1

def IsDistanceRegularGraph (d : Nat) (b c : Nat → Nat) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (adj : α → α → Bool) (dist : α → α → Nat),
    (∀ x : α, dist x x = 0) ∧
    (∀ x y : α, dist x y = dist y x) ∧
    (∀ x y z : α, dist x z ≤ dist x y + dist y z) ∧
    (∀ x y : α, dist x y = 0 → x = y) ∧
    (∀ x y : α, dist x y ≤ d) ∧
    (∃ x y : α, dist x y = d) ∧
    (∀ (i : Nat) (u v : α), 1 ≤ i → i ≤ d → dist u v = i →
      (Finset.filter (fun w => adj v w = true ∧ dist u w = i - 1) Finset.univ).card = c i) ∧
    (∀ (i : Nat) (u v : α), i < d → dist u v = i →
      (Finset.filter (fun w => adj v w = true ∧ dist u w = i + 1) Finset.univ).card = b i)

def IsIntersectionArray (d : Nat) (b c : Nat → Nat) : Prop :=
  IsDistanceRegularGraph d b c

def claim_1 : Prop :=
  ∀ (d : Nat) (hd : 1 ≤ d) (b c : Nat → Nat),
    IsIntersectionArray d b c →
    (d ≥ 2 → b 0 > b 1) ∧
    (∀ i : Nat, 1 ≤ i → i + 1 ≤ d - 1 → b i ≥ b (i + 1)) ∧
    b (d - 1) > 0 ∧
    c 1 = 1 ∧
    (∀ i : Nat, 1 ≤ i → i + 1 ≤ d → c i ≤ c (i + 1)) ∧
    c d ≤ b 0

end Audit.A3528s1
