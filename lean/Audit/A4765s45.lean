import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s45

def piece {L : Type} [CompleteLattice L] (a b : L) (P : L → L → L) : Prop :=
  (∀ y ∈ Set.Icc a b, P a y = a) ∧
  (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    P x y ∈ Set.Icc a b ∧ P x y ≤ x ⊓ y ∧ P x y = P y x ∧
    ∀ z ∈ Set.Icc a b,
      (y ≤ z → P x y ≤ P x z) ∧ P (P x y) z = P x (P y z)) ∧
  (∀ x ∈ Set.Icc a b, ∀ S : Set L, S ⊆ Set.Icc a b → S.Nonempty →
    P x (sSup S) = sSup (P x '' S))

-- There are n pieces and n+1 cuts, indexed from zero.
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (n : ℕ), 0 < n →
  ∀ (c : ℕ → L) (P : ℕ → L → L → L) (T : L → L → L),
    c 0 = ⊥ → c n = ⊤ → (∀ i < n, c i < c (i+1)) →
    (∀ x : L, ∀ i ≤ n, x ≤ c i ∨ c i ≤ x) →
    (∀ i < n, piece (c i) (c (i+1)) (P i)) →
    (∀ x ∈ Set.Icc (c (n-1)) (c n), P (n-1) (c n) x = x) →
    (∀ i < n, ∀ x ∈ Set.Ioc (c i) (c (i+1)), ∀ y ∈ Set.Ioc (c i) (c (i+1)),
      T x y = P i x y) →
    (∀ x y, (¬ ∃ i < n, x ∈ Set.Ioc (c i) (c (i+1)) ∧ y ∈ Set.Ioc (c i) (c (i+1))) →
      T x y = x ⊓ y) →
    ∀ i < n, ∀ x ∈ Set.Ioc (c i) (c (i+1)), ∀ y ∈ Set.Ioc (c i) (c (i+1)),
      ∀ z ≤ c i,
        T (T x y) z = T (P i x y) z ∧
        T (P i x y) z = P i x y ⊓ z ∧
        P i x y ⊓ z = z ∧ z = T x z ∧ T x z = T x (y ⊓ z) ∧
        T x (y ⊓ z) = T x (T y z)

end Audit.A4765s45
