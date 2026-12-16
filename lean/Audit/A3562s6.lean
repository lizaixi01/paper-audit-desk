import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s6

def iterSumSet {G : Type*} [AddCommGroup G] (A : Set G) : ℕ → Set G
  | 0 => {0}
  | n + 1 => {z | ∃ x ∈ iterSumSet A n, ∃ y ∈ A, x + y = z}

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] (A : Set G),
    A.Finite →
    (fun x => -x) '' A = A →
    ∀ C : ℕ, 1 ≤ C →
      (iterSumSet A 4).ncard ≤ C * A.ncard →
      ∀ k : ℕ, 4 ≤ k →
        (iterSumSet A k).ncard ≤ (C + k - 3).choose (k - 2) * C * A.ncard

end Audit.A3562s6
