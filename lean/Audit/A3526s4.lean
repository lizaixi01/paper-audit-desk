import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s4

def shiftingPrecedes (A B : Finset ℕ) : Prop :=
  A ≠ B ∧ ∃ h : A.card = B.card,
    ∀ i : Fin A.card, A.orderEmbOfFin rfl i ≤ B.orderEmbOfFin h.symm i

def IsInitial (m k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 m → B.card = k →
    shiftingPrecedes B A → B ∈ F

noncomputable def matchingNumber (F : Finset (Finset ℕ)) : ℕ :=
  sSup {s : ℕ | ∃ M : Finset (Finset ℕ), M ⊆ F ∧ M.card = s ∧
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)}

def claim_1 : Prop :=
  ∀ (m k s : ℕ) (F : Finset (Finset ℕ)),
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m ∧ A.card = k) →
    IsInitial m k F →
    matchingNumber F ≤ s →
    (Finset.image (fun j => (j + 1) * (s + 1)) (Finset.range k)) ∉ F ∧
    ∀ A ∈ F, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧
      (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card ≥ i

end Audit.A3526s4
