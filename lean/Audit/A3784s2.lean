import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784s2

open scoped BigOperators

def evaluatedCode {F : Type} [Field F] {n : ℕ} (k t h : ℕ) (α v : Fin n → F) (η : F) :
    Set (Fin n → F) :=
  {c | ∃ a : Fin k → F, ∀ j : Fin n, c j = v j *
    (∑ i : Fin k, a i * α j ^ (i : ℕ) +
      (if hh : h < k then η * a ⟨h,hh⟩ * α j ^ (k-1+t) else 0))}

def selfDual {F : Type} [Field F] {n : ℕ} (C : Set (Fin n → F)) : Prop :=
  ∀ z : Fin n → F, z ∈ C ↔ ∀ w ∈ C, ∑ i : Fin n, z i * w i = 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p t s m : ℕ), Nat.Prime p → Odd p → 0 < t → 0 < s → 0 < m →
    (∃ a : ℕ, (m : ℚ)/2 = (s : ℚ)*(a : ℚ)) →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p^m →
    ∀ (K : Subfield F), Nat.card K = p^s →
    ∀ (β : F), β ≠ 0 → β ∉ K →
    ∀ (α : Fin (p^s-1) → F), Function.Injective α →
    Set.range α = {x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β+a} →
    ∀ (v : Fin (p^s-1) → F), (∀ i, v i ^ 2 = (α i)⁻¹) →
    selfDual (evaluatedCode ((p^s-1)/2) 1 ((p^s-1)/2-1) α v (-2 * β⁻¹))

end Audit.A3784s2
