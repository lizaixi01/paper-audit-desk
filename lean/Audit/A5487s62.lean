import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5487s62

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

noncomputable def combine (L : D → D → D) (T : I → I → I) (f g : F) (x : D) : I :=
  if x = ⊤ then 1 else sSup {u | ∃ r s : D, L r s < x ∧ u = T (f r) (g s)}

noncomputable def dualMap (T : I → I → I) (L : D → D → D) (u v : I → D) (y : I) :=
  sInf {r : D | ∃ p q, y < T p q ∧ r = L (u p) (v q)}

def claim_1 : Prop := ∀ (T : I → I → I) (L : D → D → D),
    opLaw 1 T → Continuous (Function.uncurry T) → opLaw 0 L →
    Continuous (Function.uncurry L) →
    ((∀ f g : F, distLaw f → distLaw g → Continuous (inverse f) → Continuous (inverse g) →
       Continuous (dualMap T L (inverse f) (inverse g))) ↔
     (∀ f g : F, distLaw f → distLaw g → StrictMono f → StrictMono g →
       StrictMono (combine L T f g)))

end Audit.A5487s62
