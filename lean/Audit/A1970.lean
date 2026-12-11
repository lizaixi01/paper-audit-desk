import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

set_option autoImplicit false

namespace Audit.A1970

def nonnegative {α : Type} (f : Set α → ℝ) : Prop := ∀ a, 0 ≤ f a

def submodular {α : Type} (f : Set α → ℝ) : Prop :=
  ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b

def modular {α : Type} (f : Set α → ℝ) : Prop :=
  ∀ a b, f (a ∪ b) + f (a ∩ b) = f a + f b

def symmetricDifference {α : Type} (a b : Set α) : Set α := (a \ b) ∪ (b \ a)

noncomputable def intersectionDistance {α : Type} (f : Set α → ℝ) (a b : Set α) : ℝ :=
  if f (a ∪ b) = 0 then 0 else 1 - f (a ∩ b) / f (a ∪ b)

noncomputable def differenceDistance {α : Type} (f : Set α → ℝ) (a b : Set α) : ℝ :=
  if f (a ∪ b) = 0 then 0 else (f (symmetricDifference a b) - f ∅) / f (a ∪ b)

def claim_1 : Prop :=
  ∀ (α : Type) (f : Set α → ℝ), nonnegative f → Monotone f → submodular f →
    ∀ a b c, f (a ∩ c) * f (b ∪ c) + f (a ∪ c) * f (b ∩ c) ≤ f c * (f a + f b)

def claim_2 : Prop :=
  ∀ (α : Type) (f : Set α → ℝ), nonnegative f → Monotone f → submodular f →
    ∀ a b, f (a ∩ b) * f (a ∪ b) ≤ f a * f b

def claim_3 : Prop :=
  ∀ (α : Type) (f : Set α → ℝ), nonnegative f → Monotone f → modular f →
    ∀ a b c, intersectionDistance f a b ≤ intersectionDistance f a c + intersectionDistance f c b

def claim_4 : Prop :=
  ∀ (α : Type) (f : Set α → ℝ), nonnegative f → Monotone f → submodular f →
    ∀ a b c, differenceDistance f a b ≤ differenceDistance f a c + differenceDistance f c b

end Audit.A1970
