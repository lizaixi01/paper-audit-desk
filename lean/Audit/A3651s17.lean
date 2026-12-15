import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s17

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ),
  (∀ j : Fin m, ∑ i : Fin n, X i j = 0) →
  (∀ j : Fin m, ∑ i : Fin n, (X i j) ^ 2 = 1) →
  (LinearIndependent ℝ (fun j : Fin m => fun i : Fin n => X i j)) →
  ∀ (A : ℕ → (Fin n → ℝ) → Finset (Fin m))
    (mu : ℕ → (Fin n → ℝ) → (Fin n → ℝ)),
  ∃ (G : ℕ → Set (Fin n → ℝ)),
  (∀ k : ℕ, k ≤ m →
    IsOpen (G k) ∧
    MeasureTheory.volume ((Set.univ : Set (Fin n → ℝ)) \ G k) = 0 ∧
    (∀ y ∈ G k, ∃ U, IsOpen U ∧ y ∈ U ∧
      ∃ S : Finset (Fin m), ∀ z ∈ U, A k z = S) ∧
    (∀ y ∈ G k, ∃ U, IsOpen U ∧ y ∈ U ∧
      ∃ S : Finset (Fin m), ∀ z ∈ U, A (k + 1) z = S) ∧
    (∀ y ∈ G k, (A (k + 1) y).card = (A k y).card + 1) ∧
    (∀ y ∈ G k, ∃ U, IsOpen U ∧ y ∈ U ∧
      ∃ M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
        ∀ z ∈ U, mu k z = M z)) ∧
  (∀ k j : ℕ, k ≤ j → j ≤ m → G k ⊇ G j)

end Audit.A3651s17
