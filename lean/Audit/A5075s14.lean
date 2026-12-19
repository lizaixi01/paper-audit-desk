import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s14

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

def fromLeft (F U : Op) : Prop :=
  ∀ x y z, U y z < ⊤ → F x (U y z) = U (F x y) (F x z)

def onlyOne (P Q : Prop) : Prop := (P ∨ Q) ∧ ¬ (P ∧ Q)

def productTail (F : Op) (a : Truth) : Prop :=
  ∀ x y, a ≤ x → a ≤ y → a ≤ F x y ∧ (F x y).val = x.val * y.val

def separate (F : Op) (k : Truth) : Prop :=
  ∀ x y, x ≤ k → k ≤ y → F x y = k ∧ F y x = k

def nilSum (S : Op) : Prop :=
  unitOp S ⊥ ∧ Continuous (Function.uncurry S) ∧
  ∀ x, ⊥ < x → x < ⊤ → ∃ n : ℕ, 0 < n ∧ (S x)^[n] ⊥ = ⊤

noncomputable def position (a x : Truth) : Truth :=
  ⟨max 0 (min 1 ((x.val - a.val)/(1-a.val))),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

noncomputable def highValue (a : Truth) (S : Op) (x y : Truth) : ℝ :=
  if a ≤ x ∧ a ≤ y then a.val + (1-a.val) * (S (position a x) (position a y)).val
  else (max x y).val

-- A₁, A₂, A₃ and B are restrictions of the given continuous increasing F.
def pieces43 (F : Op) (k e : Truth) : Prop :=
  (∀ x, x ≤ e → F ⊥ x = x ∧ F x ⊥ = x) ∧
  (∀ y, e ≤ y → y ≤ k → F ⊥ y = y) ∧
  (∀ x, e ≤ x → x ≤ k → F x e = x) ∧
  (∀ x y, e ≤ x → x ≤ k → y ≤ e → F x y = max x y) ∧
  (∀ x, k ≤ x → F ⊤ x = x ∧ F x ⊤ = x) ∧ separate F k

def claim_1 : Prop :=
  ∀ (F U : Op) (k e : Truth), relaxed F k → Continuous (Function.uncurry F) →
    ⊥ < e → e < ⊤ → unitOp U e → weakCont U e →
    (∀ x y, x < e → e < y → U x y = max x y) →
      (fromLeft F U ↔ e < k ∧ onlyOne
        (pieces43 F k e ∧ ∀ x y, U x y = if x ≤ e ∧ y ≤ e then min x y else max x y)
        (∃ (a : Truth) (S : Op), k ≤ a ∧ a < ⊤ ∧ nilSum S ∧
          (∀ x y, (U x y).val =
            if x ≤ e ∧ y ≤ e then (min x y).val else highValue a S x y) ∧
          pieces43 F k e ∧ productTail F a))

end Audit.A5075s14
