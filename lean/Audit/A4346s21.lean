import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s21

def rootedIn {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) (A : Finset (Fin n)) : Prop :=
  i ∈ A ∧ ∀ B : Finset (Fin n), i ∈ B → B ⊆ A → B ∈ F

def simplyRooted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ i ∈ A, rootedIn F i A

def rareAt {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  2 * (F.filter (fun A => i ∈ A)).card ≤ F.card

def claim_1 : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    simplyRooted F → (F.card : ℝ) ≤ (1 / 2 + c) * (2 : ℝ) ^ n →
    ∃ i : Fin n, rareAt F i

end Audit.A4346s21
