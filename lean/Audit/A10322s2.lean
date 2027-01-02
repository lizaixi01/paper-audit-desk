import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10322s2

def shiftSub (E : Set ℕ+) (n : ℕ+) : Set ℕ+ :=
  { x : ℕ+ | x + n ∈ E }

def isSyndetic (S : Set ℕ+) : Prop :=
  ∃ F : Finset ℕ+, (Set.univ : Set ℕ+) = ⋃ k ∈ F, shiftSub S k

def isThick (T : Set ℕ+) : Prop :=
  ∀ L : ℕ, ∃ a : ℕ+, ∀ i : ℕ, i < L → ⟨a.1 + i, Nat.add_pos_left a.pos i⟩ ∈ T

def isPiecewiseSyndetic (E : Set ℕ+) : Prop :=
  ∃ S T : Set ℕ+, isSyndetic S ∧ isThick T ∧ E = S ∩ T

def claim_1 : Prop :=
  ∀ (E S : Set ℕ+) (F : Finset ℕ+),
    isPiecewiseSyndetic E →
    ∃ n : ℕ+, isPiecewiseSyndetic (S ∩ ⋂ m ∈ F, shiftSub S (m * n))

end Audit.A10322s2
