import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3918s28

open Finset

abbrev Family := Finset (Finset ℕ)

def shiftOne (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A

def shiftFamily (i j : ℕ) (F : Family) : Family :=
  F.image (fun A => if shiftOne i j A ∈ F then A else shiftOne i j A)

inductive Reach (n : ℕ) (F : Family) : Family → Prop
  | start : Reach n F F
  | step {H : Family} (i j : ℕ) : Reach n F H → 2 ≤ j → j < i → i ≤ n →
      Reach n F (shiftFamily i j H)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Family,
    F ⊆ (Icc 1 n).powersetCard r →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    (∀ x ∈ Icc 1 n, ∃ A ∈ F, x ∉ A) →
    (∀ A ∈ shiftFamily 2 1 F, 1 ∈ A) →
    ∀ H : Family, Reach n F H →
      (∀ i j : ℕ, 2 ≤ j → j < i → i ≤ n → shiftFamily i j H = H) →
      Icc 2 (r + 1) ∈ H ∧
      insert 1 (Icc 3 (r + 1)) ∈ H ∧
      (∃ A ∈ F, 1 ∈ A ∧ 2 ∉ A) ∧
      ∀ A ∈ (Icc 1 (r + 1)).powersetCard r, A ∈ H ∨ (1 ∈ A ∧ 2 ∈ A)

end Audit.A3918s28
