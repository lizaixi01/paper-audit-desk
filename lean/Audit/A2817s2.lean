import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2817s2

inductive LieAlgebraType
  | B (n : ℕ)
  | C (n : ℕ)
  | F4

def admissibleLieAlgebraType : LieAlgebraType → Prop
  | LieAlgebraType.B _ => True
  | LieAlgebraType.C _ => True
  | LieAlgebraType.F4 => True

structure RootSystemData where
  roots : Type
  add : roots → roots → roots
  positiveRoots : Set roots
  shortRoots : Set roots
  shortSubsystemRoots : Set roots
  length : roots → ℝ

def IsLongRoot (D : RootSystemData) (a : D.roots) : Prop :=
  D.length a = 2

def IsShortRoot (D : RootSystemData) (a : D.roots) : Prop :=
  ¬ IsLongRoot D a

def claim_1 : Prop :=
  ∀ (g : LieAlgebraType),
    admissibleLieAlgebraType g →
    ∀ (D : RootSystemData),
      (∀ a, a ∈ D.shortRoots ↔ IsShortRoot D a) →
      D.shortSubsystemRoots ⊆ D.positiveRoots →
      ∀ gamma : D.roots,
        gamma ∈ D.positiveRoots →
        gamma ∉ D.shortSubsystemRoots →
        IsShortRoot D gamma →
        ∃ alpha : D.roots,
          ∃ beta : D.roots,
            alpha ∈ D.positiveRoots ∧
            beta ∈ D.positiveRoots ∧
            IsShortRoot D alpha ∧
            IsLongRoot D beta ∧
            gamma = D.add alpha beta

end Audit.A2817s2
