import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10321s1

def intervalOneTo (y : ℕ) : Set ℕ :=
  { x : ℕ | 1 ≤ x ∧ x ≤ y }

def FU (m : ℕ) (A : { i : ℕ // i ∈ intervalOneTo m } → Set ℕ) : Set (Set ℕ) :=
  { S : Set ℕ | ∃ I : Set { i : ℕ // i ∈ intervalOneTo m }, I ≠ ∅ ∧ S = { x : ℕ | ∃ i ∈ I, x ∈ A i } }

def isMonochromatic {α β : Type} (X : Set α) (f : { x : α // x ∈ X } → β) (U : Set α) : Prop :=
  ∃ c : β, ∀ x : α, x ∈ U → ∃ hx : x ∈ X, f ⟨x, hx⟩ = c

def hasMaxLtMin (A B : Set ℕ) : Prop :=
  ∃ a ∈ A, (∀ x ∈ A, x ≤ a) ∧ ∃ b ∈ B, (∀ y ∈ B, b ≤ y) ∧ a < b

def claim_1 : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k →
    ∃ N : ℕ, 0 < N ∧
      ∀ f : { S : Set ℕ // S ∈ Set.powerset (intervalOneTo N) } → { c : ℕ // c ∈ intervalOneTo k },
        ∃ A : { i : ℕ // i ∈ intervalOneTo m } → Set ℕ,
          (∀ i : { i : ℕ // i ∈ intervalOneTo m }, A i ⊆ intervalOneTo N) ∧
          isMonochromatic (Set.powerset (intervalOneTo N)) f (FU m A) ∧
          ∀ i : ℕ, i ∈ intervalOneTo (m - 1) →
            ∀ (hi : i ∈ intervalOneTo m) (hj : i + 1 ∈ intervalOneTo m),
              hasMaxLtMin (A ⟨i, hi⟩) (A ⟨i + 1, hj⟩)

end Audit.A10321s1
