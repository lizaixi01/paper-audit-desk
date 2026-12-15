import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s41

def dotProd (𝕜 : Type*) [Field 𝕜] (n : ℕ) (x v : Fin n → 𝕜) : 𝕜 :=
  ∑ i : Fin n, x i * v i

def claim_1 : Prop :=
  ∀ (𝕜 : Type*) [Field 𝕜] (n k : ℕ)
    (L : Submodule 𝕜 (Fin n → 𝕜)) (S : Finset (Fin n)),
    S.card = k →
    ((∀ v ∈ L, v ≠ 0 → ∃ i, i ∉ S ∧ v i ≠ 0) ↔
     (∀ a : Fin n → 𝕜, (∀ i, i ∉ S → a i = 0) →
       ∃ x : Fin n → 𝕜,
         (∀ v ∈ L, dotProd 𝕜 n x v = 0) ∧ (∀ i ∈ S, x i = a i)))

end Audit.A3713s41
