import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace Audit.A1851

def meets {n : Nat} (edge cover : Finset (Fin n)) : Prop :=
  ∃ x, x ∈ edge ∧ x ∈ cover

def adjacentOnlyOnce {n length : Nat} (edges : Fin length → Finset (Fin n)) : Prop :=
  (∀ i j, i.val+1 = j.val → ∃! x, x ∈ edges i ∧ x ∈ edges j) ∧
  (∀ i j, i.val+1 < j.val → ∀ x, x ∈ edges i → x ∈ edges j → False)

def claim_1 : Prop :=
  ∀ (n t : Nat) (cover : Finset (Fin n)) (edges : Fin (2*t+1) → Finset (Fin n)),
    cover.card = t → adjacentOnlyOnce edges →
    ¬ (∀ i, meets (edges i) cover)

def claim_2 : Prop :=
  ∀ (n t : Nat) (cover : Finset (Fin n)) (p q : Fin n)
    (edges : Fin (2*t+2) → Finset (Fin n)),
    cover.card = t → p ≠ q → p ∉ cover → q ∉ cover → adjacentOnlyOnce edges →
    ¬ (∀ i, meets (edges i) cover ∨ (p ∈ edges i ∧ q ∈ edges i))

end Audit.A1851
