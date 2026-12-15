import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s15

def ClosedFamily (F : Finset (Finset Nat)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def Frequency (F : Finset (Finset Nat)) (x : Nat) : ℚ :=
  ((F.filter fun A => x ∈ A).card : ℚ) / (F.card : ℚ)

def claim_1 : Prop :=
  (1 / (2 ^ (1 - 1 : ℕ) + 1 : ℕ) = (1 / 2 : ℚ)) ∧
    ∃ F : Finset (Finset Nat),
      F.Nonempty ∧
      ClosedFamily F ∧
      ∃ A ∈ F,
        A.card = 1 ∧
        ∃ x ∈ A, Frequency F x = (1 / 2 : ℚ)

end Audit.A2974s15
