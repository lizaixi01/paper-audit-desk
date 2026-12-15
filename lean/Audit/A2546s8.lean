import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2546s8

def PrimePower (k : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ 1 ≤ r ∧ k = p ^ r

def pairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun x : Fin m × Fin m => x.1 < x.2

def cutSet (m : ℕ) (A B : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  (pairs m).filter fun x : Fin m × Fin m =>
    (x.1 ∈ A ∧ x.2 ∈ B) ∨ (x.1 ∈ B ∧ x.2 ∈ A)

def claim_1 : Prop :=
  ∀ m k : ℕ,
    m = 4 * k →
    PrimePower k →
    let V : Finset (Fin m) := Finset.univ
    let W : Finset (Fin m × Fin m) := pairs m
    let K : Finset (Finset (Fin m × Fin m)) :=
      Finset.image (fun A : Finset (Fin m) => cutSet m A Aᶜ)
        (Finset.univ.filter fun A : Finset (Fin m) => A.card = 2 * k)
    (∀ A B : Finset (Fin m),
      A ∩ B = ∅ →
      A ∪ B = V →
      ∀ x ∈ W,
        x ∈ cutSet m A B ↔
          (x.1 ∈ A ∧ x.2 ∈ B) ∨ (x.1 ∈ B ∧ x.2 ∈ A)) ∧
    W.card = m * (m - 1) / 2 ∧
    (∀ A : Finset (Fin m),
      A.card = 2 * k →
      (cutSet m A Aᶜ).card = m * m / 4) ∧
    (∀ A : Finset (Fin m),
      A.card = 2 * k →
      cutSet m A Aᶜ ∈ K) ∧
    (∀ X ∈ K,
      X.card = m * m / 4 ∧ X ⊆ W)

end Audit.A2546s8
