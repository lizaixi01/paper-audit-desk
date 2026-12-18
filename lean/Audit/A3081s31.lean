import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s31

open Finset

def uniform (n r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, A ⊆ Icc 1 n ∧ A.card = r

def intersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B

def compress (i j : ℕ) (F : Finset (Finset ℕ)) :=
  UV.compression ({j} : Finset ℕ) {i} F

def shifted (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i j : ℕ, 1 ≤ j → j < i → i ≤ n → compress i j F = F

def indexSet (A : Finset ℕ) : Finset ℕ :=
  (range (A.card+1)).filter (fun k => k ≤ (A ∩ Icc 1 (2*k)).card)

def lastIndex (A : Finset ℕ) : ℕ :=
  (indexSet A).max' ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),Nat.zero_le _⟩⟩

def difference (A : Finset ℕ) (j : ℕ) : ℤ :=
  ((A \ Icc 1 j).card : ℤ) - ((A ∩ Icc 1 j).card : ℤ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n r : ℕ, 1 ≤ r ∧ 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    shifted n F → intersecting F → uniform n r F →
    ∀ A ∈ F, 1 ∉ A →
      (∀ j : ℕ, 1 ≤ j → j < n → |difference A j-difference A (j+1)| = 1) ∧
      (difference A (2*lastIndex A) = 0 ∧ 0 < difference A n)

end Audit.A3081s31
