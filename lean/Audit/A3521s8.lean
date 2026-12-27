import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s8

universe u v

def IsSlice {A : Type u} {F : Type v} [Mul F]
    (f : A × A × A → F) : Prop :=
  (∃ (h : A → F) (g : A × A → F),
    ∀ x y z, f (x, y, z) = h x * g (y, z)) ∨
  (∃ (h : A → F) (g : A × A → F),
    ∀ x y z, f (x, y, z) = h y * g (x, z)) ∨
  (∃ (h : A → F) (g : A × A → F),
    ∀ x y z, f (x, y, z) = h z * g (x, y))

def SliceRankLE {A : Type u} {F : Type v} [Field F]
    (f : A × A × A → F) (m : ℕ) : Prop :=
  ∃ (s : Fin m → A × A × A → F) (c : Fin m → F),
    (∀ i : Fin m, IsSlice (s i)) ∧
    ∀ x y z, f (x, y, z) =
      ∑ i : Fin m, c i * s i (x, y, z)

def SliceRankEq {A : Type u} {F : Type v} [Field F]
    (f : A × A × A → F) (m : ℕ) : Prop :=
  SliceRankLE f m ∧ ∀ r : ℕ, r < m → ¬ SliceRankLE f r

def claim_1 : Prop :=
  ∀ {A : Type u} {F : Type v} [Fintype A] [Field F]
    (T : A × A × A → F),
    (∀ x y z, T (x, y, z) ≠ 0 ↔ x = y ∧ y = z) →
    SliceRankEq T (Fintype.card A)

end Audit.A3521s8
