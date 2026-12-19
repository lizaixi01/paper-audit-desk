import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5487s48

open Set
abbrev D := ENNReal
abbrev I := Set.Icc (0 : ℝ) 1
abbrev F := D → I

def distLaw (f : F) :=
  f 0 = 0 ∧ f ⊤ = 1 ∧ Monotone f ∧
  ∀ t ∈ Ioo (0 : D) ⊤, ContinuousWithinAt f (Iic t) t

def opLaw {A : Type} [Preorder A] (e : A) (m : A → A → A) :=
  (∀ x, m e x = x) ∧ (∀ x y, m x y = m y x) ∧
  (∀ x y z, m x (m y z) = m (m x y) z) ∧
  (∀ x, Monotone (m x)) ∧ (∀ y, Monotone fun x => m x y)

def claim_1 : Prop :=
  ∀ (T : I → I → I) (L : D → D → D),
    opLaw 1 T → (∀ z : I × I, ContinuousWithinAt (Function.uncurry T) (Iic z) z) →
    opLaw 0 L → (∀ z : D × D, ContinuousWithinAt (Function.uncurry L) (Ici z) z) →
    ∀ r ∈ Ioo (0 : D) ⊤, ∀ s ∈ Ioo (0 : D) ⊤, L r s = ⊤ →
      ∀ f : F, distLaw f → sSup (f '' Iio ⊤) = 1 → StrictMono f →
        let b := max r s
        ∀ x : D, x < ⊤ →
          sSup {z | ∃ u v, L u v < x ∧ z = T (f u) (f v)} ≤ T (f b) (f b) ∧
          T (f b) (f b) < 1

end Audit.A5487s48
