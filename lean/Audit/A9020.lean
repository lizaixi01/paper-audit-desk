import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9020

open scoped Classical

def IsLeftBrace (G : Type) [AddCommGroup G] [Group G] : Prop :=
  ∀ a b c : G, a * (b + c) + a = a * b + a * c

def IsRightBrace (G : Type) [AddCommGroup G] [Group G] : Prop :=
  ∀ a b c : G, (a + b) * c + c = a * c + b * c

noncomputable def lam {G : Type} [AddCommGroup G] [Group G] (a x : G) : G :=
  a * x + -a

noncomputable def rho {G : Type} [AddCommGroup G] [Group G] (a x : G) : G :=
  x * a + -a

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Group G], IsLeftBrace G →
    (∀ a : G, (∀ x y : G, lam a (x + y) = lam a x + lam a y) ∧ Function.Bijective (lam a)) ∧
    (∀ a b : G, lam a ∘ lam b = lam (a * b))

def claim_2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Group G], IsRightBrace G →
    (∀ a : G, (∀ x y : G, rho a (x + y) = rho a x + rho a y) ∧ Function.Bijective (rho a)) ∧
    (∀ a b : G, rho a ∘ rho b = rho (b * a))

end Audit.A9020
