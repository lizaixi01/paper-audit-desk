import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s13

def permPreserves (D : Type*) (m : ℕ) (R : (Fin m → D) → Prop) (α : Equiv D D) : Prop :=
  ∀ a : Fin m → D, R a → R (α ∘ a)

def permPreservesAll (D ι : Type*) (ar : ι → ℕ) (Θ : ∀ i : ι, (Fin (ar i) → D) → Prop) (α : Equiv D D) : Prop :=
  ∀ i : ι, permPreserves D (ar i) (Θ i) α

def isAutomorphism (D ι : Type*) (ar : ι → ℕ) (Θ : ∀ i : ι, (Fin (ar i) → D) → Prop) (α : Equiv D D) : Prop :=
  ∀ i : ι, ∀ a : Fin (ar i) → D, Θ i a ↔ Θ i (α ∘ a)

def claim_1 : Prop :=
  ∀ (D ι : Type*) (ar : ι → ℕ) (Θ : ∀ i : ι, (Fin (ar i) → D) → Prop) (α : Equiv D D),
    isAutomorphism D ι ar Θ α ↔ (permPreservesAll D ι ar Θ α ∧ permPreservesAll D ι ar Θ α.symm)

end Audit.A3422s13
