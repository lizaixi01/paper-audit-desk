import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s21

open Finset

def rootedFamily {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ i : Fin n, {i} ⊆ A ∧ ∀ B, {i} ⊆ B → B ⊆ A → B ∈ F

def rareIn {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  ((F.filter (fun A => i ∈ A)).card : ℝ) ≤ (F.card : ℝ) / 2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ c : ℝ, c > 0 ∧ ∀ n : ℕ, 0 < n →
    ∀ F : Finset (Finset (Fin n)), rootedFamily F →
    (F.card : ℝ) ≤ ((1 : ℝ)/2 + c) * (2 : ℝ)^n →
      ∃ i : Fin n, rareIn F i

end Audit.A4346s21
