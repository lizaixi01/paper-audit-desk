import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s15

def qCoset (q n i : Nat) : Finset Nat :=
  (Finset.range n).image (fun j => (i * q ^ j) % n)

def isCosetLeader (q n i : Nat) : Prop :=
  i < n ∧ ∀ j ∈ qCoset q n i, i ≤ j

def isThirdLargestCosetLeader (q n δ : Nat) : Prop :=
  isCosetLeader q n δ ∧
  (∃ a b, a ≠ b ∧ isCosetLeader q n a ∧ isCosetLeader q n b ∧
    δ < a ∧ δ < b ∧
    ∀ c, isCosetLeader q n c → δ < c → c = a ∨ c = b)

def claim_1 : Prop :=
  ∀ (q p m : Nat),
    Nat.Prime p →
    (∃ k : Nat, 1 ≤ k ∧ q = p ^ k) →
    4 ≤ m →
    let n := q ^ m - 1
    let δ₃ := (q - 1) * q ^ (m - 1) - 1 - q ^ ((m + 1) / 2)
    isThirdLargestCosetLeader q n δ₃ ∧ (qCoset q n δ₃).card = m

end Audit.A3424s15
