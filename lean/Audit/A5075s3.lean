import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s3

abbrev Truth := Set.Icc (0:ℝ) 1
abbrev Op := Truth → Truth → Truth

def orderPreserving (F : Op) : Prop :=
  (∀ x, Monotone (F x)) ∧ (∀ y, Monotone (fun x => F x y))

def relaxed (F : Op) (k : Truth) : Prop :=
  orderPreserving F ∧
  (∀ x, x ≤ k → F ⊥ x = x) ∧ (∀ x, k ≤ x → F ⊤ x = x) ∧
  (∀ x, F k x = k ∧ F x k = k)

def unitOp (U : Op) (e : Truth) : Prop :=
  orderPreserving U ∧ (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧ ∀ x, U x e = x

def weakCont (U : Op) (e : Truth) : Prop :=
  ContinuousOn (Function.uncurry U) ((Set.Iic e) ×ˢ (Set.Iic e)) ∧
  ContinuousOn (Function.uncurry U) ((Set.Ici e) ×ˢ (Set.Ici e))

noncomputable def extension (F : Op) (f g : Truth → Truth) (z : Truth) : Truth :=
  sSup {u | ∃ x y, F x y = z ∧ u = min (f x) (g y)}

def convexTruth (h : Truth → Truth) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → min (h x) (h z) ≤ h y

def claim_1 : Prop :=
  ∀ (F U : Op) (k e : Truth),
    relaxed F k → (∀ x y, F x y = F y x) → (∀ x y z, F (F x y) z = F x (F y z)) →
    Continuous (Function.uncurry F) → unitOp U e → (∀ x, U x x = x) →
    ∀ f, convexTruth f → ∀ g h,
      extension F f (extension U g h) = extension U (extension F f g) (extension F f h)

end Audit.A5075s3
