import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s20

def rootedIn {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) (A : Finset (Fin n)) : Prop :=
  i ∈ A ∧ ∀ B : Finset (Fin n), i ∈ B → B ⊆ A → B ∈ F

def simplyRooted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ i ∈ A, rootedIn F i A

def uniquelyRooted {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  ∃ i ∈ A, rootedIn F i A ∧ ∀ j ∈ A, rootedIn F j A → j = i

def claim_1 : Prop := by
  classical
  exact ∀ (n : ℕ) (F : Finset (Finset (Fin n))), simplyRooted F →
    (F.filter (uniquelyRooted F)).card ≤ 2 ^ (n - 1)

end Audit.A4346s20
