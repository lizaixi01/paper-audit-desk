import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s15

def IsEdge (r q p : ℕ) (e : Finset (Fin q × Fin p)) : Prop :=
  e.card = r ∧ ∀ x ∈ e, ∀ y ∈ e, x.1 = y.1 → x = y

def IsQClique (r q p : ℕ) (Q : Finset (Fin q × Fin p)) : Prop :=
  Q.card = q ∧ ∀ x ∈ Q, ∀ y ∈ Q, x.1 = y.1 → x = y

def IsDecomposition (r q p : ℕ) (A : Set (Finset (Fin q × Fin p))) : Prop :=
  (∀ Q ∈ A, IsQClique r q p Q) ∧
  ∀ e : Finset (Fin q × Fin p), IsEdge r q p e →
    ∃! Q : Finset (Fin q × Fin p), Q ∈ A ∧ e ⊆ Q

def claim_1 : Prop :=
  ∀ (q r p : ℕ), 1 ≤ r → r < q → Nat.Prime p →
    2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    ∃ U U' : Set (Finset (Fin q × Fin p)),
      IsDecomposition r q p U ∧ IsDecomposition r q p U' ∧
      (∀ f ∈ U, ∀ f' ∈ U', (f ∩ f').card ≤ r) ∧
      (∀ f ∈ U, ∀ f' ∈ U', ∀ f'' ∈ U',
        f' ≠ f'' →
        (f ∩ f').card = r → (f ∩ f'').card = r →
          (f' \ f) ∩ (f'' \ f) = ∅)

end Audit.A3551s15
