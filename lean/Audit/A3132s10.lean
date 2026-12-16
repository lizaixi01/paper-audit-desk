import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s10

def partitionWeight (n : Nat) (p : Fin (n + 1) → Fin (n + 1)) : Nat :=
  ∑ i : Fin (n + 1), (i.val + 1) * (p i).val

def partitions (n : Nat) : Finset (Fin (n + 1) → Fin (n + 1)) :=
  Finset.univ.filter (fun p => partitionWeight n p = n)

def partitionEntry (n : Nat) (p : Fin (n + 1) → Fin (n + 1)) (i : Nat) : Nat :=
  if h : i < n + 1 then (p ⟨i, h⟩).val else 0

def partitionFormula (n : Nat) : Nat :=
  ∑ p ∈ partitions n,
    (∏ j ∈ Finset.Ico 1 (n / 2 + 1),
      (2 * j) ^ (2 * partitionEntry n p (4 * j)) *
        Nat.factorial (2 * partitionEntry n p (4 * j))) *
    (∏ j ∈ Finset.range (n / 2 + 1),
      (2 * j + 1) ^
          (partitionEntry n p (2 * j + 1) +
            2 * partitionEntry n p (4 * j + 2)) *
        Nat.factorial
          (partitionEntry n p (2 * j + 1) +
            2 * partitionEntry n p (4 * j + 2)))

def permutationDelta {n : Nat} (σ : Equiv.Perm (Fin n)) : Nat :=
  if σ = 1 then 1 else 0

def deltaSum (n : Nat) : Nat :=
  ∑ γ : Equiv.Perm (Fin n),
    ∑ σ₁ : Equiv.Perm (Fin n),
      ∑ σ₂ : Equiv.Perm (Fin n),
        permutationDelta (γ * σ₁ * γ⁻¹ * σ₁⁻¹) *
          permutationDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹)

def claim_1 : Prop :=
  ∀ n : Nat,
    (deltaSum n : ℚ) / (Nat.factorial n : ℚ) = (partitionFormula n : ℚ)

end Audit.A3132s10
