import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5487s58

open Set
abbrev D := ENNReal
abbrev I := Set.Icc (0 : ℝ) 1
abbrev F := D → I

def distLaw (f : F) :=
  f 0 = 0 ∧ f ⊤ = 1 ∧ Monotone f ∧
  ∀ t ∈ Ioo (0 : D) ⊤, ContinuousWithinAt f (Iic t) t

noncomputable def inverse (f : F) (y : I) : D := sInf {x : D | y < f x}

def opLaw {A : Type} [Preorder A] (e : A) (m : A → A → A) :=
  (∀ x, m e x = x) ∧ (∀ x y, m x y = m y x) ∧
  (∀ x y z, m x (m y z) = m (m x y) z) ∧
  (∀ x, Monotone (m x)) ∧ (∀ y, Monotone fun x => m x y)

noncomputable def embed (x : I) : D := ENNReal.ofReal x.val

noncomputable def level (L : D → D → D) (u v : I → D) (y : I) :=
  sInf {r : D | ∃ p q : I, L (embed p) (embed q) = embed y ∧ r = L (u p) (v q)}

def claim_1 : Prop :=
  ∀ (T : I → I → I) (L : D → D → D), opLaw 1 T → Continuous (Function.uncurry T) →
    opLaw 0 L → (∀ z : D × D, ContinuousWithinAt (Function.uncurry L) (Ici z) z) →
    ∀ f g : F, distLaw f → distLaw g →
    ∀ y : I, level L (inverse f) (inverse g) y = ⊤ →
    ∀ n : ℕ, 0 < n → ∃ p q : I, T p q = y ∧
      L (inverse f p) (inverse g q) < level L (inverse f) (inverse g) y + 1/(n:D)

end Audit.A5487s58
