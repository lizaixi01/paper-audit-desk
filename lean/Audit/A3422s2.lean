import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s2

structure RStruct where
  carrier : Type
  symbols : ℕ → Type
  rel : ∀ n, symbols n → (Fin n → carrier) → Prop
  typ : ∀ n, (Fin n → carrier) → Type

def FiniteSig (Ξ : RStruct) : Prop :=
  (∀ n, Finite (Ξ.symbols n)) ∧ ∃ N, ∀ n, N < n → IsEmpty (Ξ.symbols n)

def EmbInto (Ξ : RStruct) (F G : Finset Ξ.carrier) (f : Ξ.carrier → Ξ.carrier) : Prop :=
  Set.InjOn f F ∧
  (∀ x ∈ F, f x ∈ G) ∧
  ∀ n (s : Ξ.symbols n) (t : Fin n → Ξ.carrier),
    (∀ i, t i ∈ F) →
      (Ξ.rel n s t ↔ Ξ.rel n s (fun i => f (t i))) ∧
      Ξ.typ n t = Ξ.typ n (fun i => f (t i))

def OrderedStruct (Ξ : RStruct) : Prop :=
  ∃ r : Ξ.symbols 2,
    (∀ x, ¬ Ξ.rel 2 r ![x, x]) ∧
    (∀ x y z, Ξ.rel 2 r ![x, y] → Ξ.rel 2 r ![y, z] → Ξ.rel 2 r ![x, z]) ∧
    (∀ x y, x ≠ y → Ξ.rel 2 r ![x, y] ∨ Ξ.rel 2 r ![y, x]) ∧
    (∀ x y, x ≠ y → ¬ (Ξ.rel 2 r ![x, y] ∧ Ξ.rel 2 r ![y, x]))

def RamseyAge (Ξ : RStruct) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ H P : Finset Ξ.carrier,
    ∃ S : Finset Ξ.carrier,
      ∀ c : {f : Ξ.carrier → Ξ.carrier // EmbInto Ξ P S f} → Fin k,
        ∃ h : {f : Ξ.carrier → Ξ.carrier // EmbInto Ξ H S f},
          ∀ p q : {f : Ξ.carrier → Ξ.carrier // EmbInto Ξ P S f},
            (∀ x ∈ P, ∃ y ∈ H, p.1 x = h.1 y) →
            (∀ x ∈ P, ∃ y ∈ H, q.1 x = h.1 y) →
            c p = c q

def claim_1 : Prop :=
  ∀ (m : ℕ) (Ξ : Fin m → RStruct),
    (∀ i, OrderedStruct (Ξ i)) →
    (∀ i, RamseyAge (Ξ i)) →
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (n : ℕ) (a : Fin n → ∀ i, (Ξ i).carrier) (F : ∀ i, Finset (Ξ i).carrier),
      ∃ S : ∀ i, Finset (Ξ i).carrier,
        ∀ c : {t : Fin n → ∀ i, (Ξ i).carrier //
            (∀ j i, t j i ∈ S i) ∧
            ∀ i, (Ξ i).typ n (fun j => t j i) = (Ξ i).typ n (fun j => a j i)} → Fin k,
          ∃ e : ∀ i, (Ξ i).carrier → (Ξ i).carrier,
            (∀ i, EmbInto (Ξ i) (F i) (S i) (e i)) ∧
            ∀ t₁ t₂ : {t : Fin n → ∀ i, (Ξ i).carrier //
                (∀ j i, t j i ∈ S i) ∧
                ∀ i, (Ξ i).typ n (fun j => t j i) = (Ξ i).typ n (fun j => a j i)},
              (∀ j i, ∃ x ∈ F i, t₁.1 j i = e i x) →
              (∀ j i, ∃ x ∈ F i, t₂.1 j i = e i x) →
              c t₁ = c t₂

end Audit.A3422s2
