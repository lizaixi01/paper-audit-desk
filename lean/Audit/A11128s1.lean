import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Ring.Parity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11128s1

open Finset

def meetSets {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Fin n) :=
  univ.filter fun x => ∀ B ∈ S, x ∈ B

def evenAt {n : ℕ} (A : Finset (Finset (Fin n))) (t : ℕ) : Prop :=
  ∀ S ⊆ A, S.Nonempty → S.card = t → Even (meetSets S).card

def claim_1 : Prop :=
  ∀ (n k : ℕ) (A : Finset (Finset (Fin n))), 2 ≤ k →
    (∀ t, 1 ≤ t → t ≤ k → evenAt A t) → ¬ evenAt A (k+1) →
    A.card * 2 ^ (2 ^ k) ≤ 2 ^ (n / 2 + k + 2)

end Audit.A11128s1
