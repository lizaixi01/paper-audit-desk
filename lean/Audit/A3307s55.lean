import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s55

structure Ultrafilt where
  sets : Set (Set ℕ)
  nonempty : sets.Nonempty
  upward : ∀ {A B : Set ℕ}, A ∈ sets → A ⊆ B → B ∈ sets
  inter : ∀ {A B : Set ℕ}, A ∈ sets → B ∈ sets → A ∩ B ∈ sets
  compl : ∀ A : Set ℕ, (A ∈ sets) ↔ (Aᶜ ∉ sets)

def setSub (A : Set ℕ) (n : ℕ) : Set ℕ := {m : ℕ | m + n ∈ A}

def ufSub (A : Set ℕ) (p : Ultrafilt) : Set ℕ := {n : ℕ | setSub A n ∈ p.sets}

def ufAdd (p q : Ultrafilt) : Set (Set ℕ) := {A : Set ℕ | ufSub A q ∈ p.sets}

def betaN : Set Ultrafilt := Set.univ

def claim_1 : Prop :=
  ∃ p : Ultrafilt, ∃ q : Ultrafilt, p ∈ betaN ∧ q ∈ betaN ∧ ufAdd p q ≠ ufAdd q p

end Audit.A3307s55
