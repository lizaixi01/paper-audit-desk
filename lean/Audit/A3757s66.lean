import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s66

open Classical

def supp (ρ : ℕ → ℚ) : Set ℕ := {i | ρ i ≠ 0}

noncomputable def delta (ρ : ℕ → ℚ) : ℤ :=
  if h : ∃ i, ρ i ≠ 0 then (Nat.find h : ℤ) else -1

noncomputable def Delta (ρ : ℕ → ℚ) : ℤ :=
  if h : ∃ i, ρ i ≠ 0 ∧ ∀ j, i < j → ρ j = 0 then (Nat.find h : ℤ) else -1

def eseq (i : ℕ) : ℕ → ℚ := fun j => if j = i then 1 else 0

def subSmall (ρ : ℕ → ℚ) (a b : ℕ) : ℕ → ℚ :=
  fun j => ρ j - ρ a * eseq a j - (a : ℚ) / b * ρ a * eseq b j

def subLarge (ρ : ℕ → ℚ) (a b : ℕ) : ℕ → ℚ :=
  fun j => ρ j - (b : ℚ) / a * ρ b * eseq a j - ρ b * eseq b j

def claim_1 : Prop :=
  ∀ ρ : ℕ → ℚ, (∀ i, 0 ≤ ρ i) → Set.Finite (supp ρ) → delta ρ ≠ -1 →
    (((delta ρ : ℚ) * ρ (delta ρ).toNat ≤ (Delta ρ : ℚ) * ρ (Delta ρ).toNat) →
        supp (subSmall ρ (delta ρ).toNat (Delta ρ).toNat) ⊂ supp ρ) ∧
    (¬ ((delta ρ : ℚ) * ρ (delta ρ).toNat ≤ (Delta ρ : ℚ) * ρ (Delta ρ).toNat) →
        supp (subLarge ρ (delta ρ).toNat (Delta ρ).toNat) ⊂ supp ρ)

end Audit.A3757s66
