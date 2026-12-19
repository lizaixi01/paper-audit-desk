import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7585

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
    (∀ a : G, Function.Bijective (lam a)) ∧
    (∀ a b : G, lam a ∘ lam b = lam (a * b))

def claim_2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Group G], IsRightBrace G →
    (∀ a : G, Function.Bijective (rho a)) ∧
    (∀ a b : G, rho a ∘ rho b = rho (b * a))

noncomputable def sigma {X : Type} (r : X × X → X × X) (x y : X) : X :=
  (r (x, y)).1

def r1 {X : Type} (r : X × X → X × X) (p : X × X × X) : X × X × X :=
  ((r (p.1, p.2.1)).1, (r (p.1, p.2.1)).2, p.2.2)

def r2 {X : Type} (r : X × X → X × X) (p : X × X × X) : X × X × X :=
  (p.1, (r (p.2.1, p.2.2)).1, (r (p.2.1, p.2.2)).2)

def YBCond {X : Type} (r : X × X → X × X) : Prop :=
  ∀ p : X × X × X, r1 r (r2 r (r1 r p)) = r2 r (r1 r (r2 r p))

def Prop31Cond {X : Type} [Nonempty X] (r : X × X → X × X) : Prop :=
  ∀ x y : X,
    (fun z : X => sigma r x (sigma r (Function.invFun (sigma r x) y) z)) =
      (fun z : X => sigma r y (sigma r (Function.invFun (sigma r y) x) z))

def claim_3 : Prop :=
  ∀ (X : Type) [Nonempty X] (r : X × X → X × X),
    Function.Involutive r → (∀ x : X, Function.Bijective (sigma r x)) →
    (YBCond r ↔ Prop31Cond r)

end Audit.A7585
