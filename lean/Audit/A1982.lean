import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1982

def unitInterval (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
abbrev Operation := ℝ → ℝ → ℝ

def normConditions (T : Operation) : Prop :=
  (∀ x y, unitInterval x → unitInterval y → unitInterval (T x y)) ∧
  (∀ x y, unitInterval x → unitInterval y → T x y = T y x) ∧
  (∀ x, unitInterval x → T 1 x = x) ∧
  (∀ x y z, unitInterval x → unitInterval y → unitInterval z → y ≤ z → T x y ≤ T x z)

def homogeneous (T F : Operation) : Prop :=
  ∀ t x y, unitInterval t → unitInterval x → unitInterval y → T (t*x) (t*y) = F t (T x y)

def pointwiseEqual (T S : Operation) : Prop :=
  ∀ x y, unitInterval x → unitInterval y → T x y = S x y

def claim_1 : Prop :=
  (∀ T F G, normConditions T → homogeneous T F → homogeneous T G → pointwiseEqual F G) ∧
    (∀ T S F, normConditions T → normConditions S → homogeneous T F → homogeneous S F →
      pointwiseEqual T S)

def equalsMinimum (T : Operation) : Prop := pointwiseEqual T min
def equalsProduct (F : Operation) : Prop := pointwiseEqual F (fun x y => x*y)
def swapsArguments (F : Operation) : Prop := pointwiseEqual F (fun x y => F y x)
def neutralAux (F : Operation) : Prop := ∀ x, unitInterval x → F x 1 = x

def claim_2 : Prop :=
  ∀ T F, normConditions T → homogeneous T F →
    (equalsMinimum T → equalsProduct F) ∧
    (equalsProduct F → swapsArguments F) ∧
    (swapsArguments F → neutralAux F) ∧
    (neutralAux F → equalsMinimum T)

end Audit.A1982
