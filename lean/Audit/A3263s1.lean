import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s1

def IsLeftBrace (B : Type) [AddCommGroup B] (m : B → B → B) : Prop :=
  (∀ a b c : B, m a (m b c) = m (m a b) c) ∧
  (∀ a : B, m 0 a = a ∧ m a 0 = a) ∧
  (∀ a : B, ∃ a' : B, m a a' = 0 ∧ m a' a = 0) ∧
  (∀ a b c : B, m a (b + c) + a = m a b + m a c)

def lambdaFun (B : Type) [AddCommGroup B] (m : B → B → B) (a b : B) : B :=
  m a b - a

def InSocle (B : Type) [AddCommGroup B] (m : B → B → B) (a : B) : Prop :=
  ∀ b : B, m a b - a = b

def IsSigmaMorphism (B H : Type) [AddCommGroup B] [AddCommGroup H]
    (mB : B → B → B) (sigma : B → (H ≃+ H)) : Prop :=
  (∀ x : H, sigma 0 x = x) ∧
  (∀ a b : B, ∀ x : H, sigma (mB a b) x = sigma a (sigma b x))

def NewMul (H B : Type) [AddCommGroup H] [AddCommGroup B]
    (sigma : B → (H ≃+ H)) (h : H →+ B) (x y : H) : H :=
  x + sigma (h x) y

def BraceIsoSame (H : Type) [AddCommGroup H] (m1 m2 : H → H → H) : Prop :=
  ∃ F : H ≃+ H, ∀ x y : H, F (m1 x y) = m2 (F x) (F y)

def SigmaHypotheses (B H : Type) [AddCommGroup B] [AddCommGroup H]
    (mB : B → B → B) (sigma : B → (H ≃+ H)) (h : H →+ B) : Prop :=
  IsSigmaMorphism B H mB sigma ∧
  Function.Injective sigma ∧
  Function.Surjective h ∧
  (∀ g : B, ∀ u : H, h (sigma g u) = lambdaFun B mB g (h u))

def claim_1 : Prop :=
  ∀ (H B : Type) [AddCommGroup H] [AddCommGroup B] (mB : B → B → B),
    IsLeftBrace B mB →
    ∀ (sigma : B → (H ≃+ H)) (h : H →+ B),
      SigmaHypotheses B H mB sigma h →
      IsLeftBrace H (NewMul H B sigma h) ∧
      (∀ x y : H, h (NewMul H B sigma h x y) = mB (h x) (h y)) ∧
      (∀ a : H, InSocle H (NewMul H B sigma h) a ↔ h a = 0) ∧
      (∃ e : (H ⧸ AddMonoidHom.ker h) ≃ B,
        (∀ x : H, e ((QuotientAddGroup.mk' (AddMonoidHom.ker h)) x) = h x) ∧
        (∀ x y : H,
          e ((QuotientAddGroup.mk' (AddMonoidHom.ker h)) (NewMul H B sigma h x y)) =
            mB (e ((QuotientAddGroup.mk' (AddMonoidHom.ker h)) x))
               (e ((QuotientAddGroup.mk' (AddMonoidHom.ker h)) y)))) ∧
      (∀ (sigma' : B → (H ≃+ H)) (h' : H →+ B),
        SigmaHypotheses B H mB sigma' h' →
        (BraceIsoSame H (NewMul H B sigma h) (NewMul H B sigma' h') ↔
          ∃ F : H ≃+ H, ∀ u y : H,
            sigma' (h' u) y = F.symm (sigma (h (F u)) (F y)))) ∧
      (∀ (G : Type) [AddCommGroup G] (mG : G → G → G),
        IsLeftBrace G mG →
        ∀ (Q : Type) [AddCommGroup Q] (mQ : Q → Q → Q)
          (hG : G →+ Q) (sigmaG : Q → (G ≃+ G)),
          IsLeftBrace Q mQ →
          Function.Surjective hG →
          (∀ a b : G, hG (mG a b) = mQ (hG a) (hG b)) →
          (∀ a : G, hG a = 0 ↔ InSocle G mG a) →
          (∀ a b : G, sigmaG (hG a) b = lambdaFun G mG a b) →
          SigmaHypotheses Q G mQ sigmaG hG)

end Audit.A3263s1
