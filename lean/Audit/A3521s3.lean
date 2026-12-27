import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s3

def SunflowerFree (n : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
    A ≠ B → A ≠ C → B ≠ C →
      ¬ (A ∩ B = A ∩ C ∧ A ∩ C = B ∩ C)

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
    SunflowerFree n F →
      F.card ≤ 3 * (n + 1) *
        (Finset.sum (Finset.range (n / 3 + 1)) (fun k => Nat.choose n k))

end Audit.A3521s3
