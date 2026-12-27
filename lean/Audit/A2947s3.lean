import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s3

def leftToRightMaximumCount (n : ℕ) (τ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter
    (fun j : Fin n => ∀ i : Fin n, i < j → τ i < τ j)).card

def classicalPatternOccurrenceCount (k n : ℕ)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter
    (fun p : (Fin k → Fin n) × (Fin k → Fin n) =>
      (∀ i j : Fin k, i < j → p.1 i < p.1 j) ∧
      (∀ i j : Fin k, i < j → p.2 i < p.2 j) ∧
      (∀ i : Fin k, τ (p.1 i) = p.2 (σ i)))).card

def claim_1 : Prop :=
  ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
    (leftToRightMaximumCount n τ : ℂ) =
      Finset.sum (Finset.range n)
        (fun m =>
          Finset.sum
            (Finset.univ.filter
              (fun σ : Equiv.Perm (Fin (m + 1)) =>
                (σ (Fin.last m)).val = 0))
            (fun σ =>
              ((-1 : ℂ) ^ m) *
                (classicalPatternOccurrenceCount (m + 1) n σ τ : ℂ)))

end Audit.A2947s3
