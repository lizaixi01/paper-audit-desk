import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s1

def IsFinitePartition {r : ℕ} (c : Fin r → Set ℕ) : Prop :=
  (∀ n : ℕ, ∃ i : Fin r, n ∈ c i) ∧
  (∀ n : ℕ, ∃! i : Fin r, n ∈ c i)

def claim_1 : Prop :=
  ∀ 𝒢 : Set (Set ℕ),
    (∀ (r : ℕ) (hr : 0 < r) (c : Fin r → Set ℕ),
      IsFinitePartition c →
        ∃ (i : Fin r) (G : Set ℕ), G ∈ 𝒢 ∧ G ⊆ c i) ↔
    (∃ U : Ultrafilter ℕ,
      ∀ A : Set ℕ, A ∈ U → ∃ G : Set ℕ, G ∈ 𝒢 ∧ G ⊆ A)

end Audit.A2861s1
