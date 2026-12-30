import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11121s1

open Finset

variable {X : Type} [DecidableEq X] [Fintype X]

def mass (F : Finset (Finset X)) (p : ℝ) : ℝ :=
  ∑ A ∈ F, p ^ A.card * (1-p) ^ (univ \ A).card

def cheap (F : Finset (Finset X)) (p : ℝ) : Prop :=
  ∃ G : Finset (Finset X), (∀ A ∈ F, ∃ S ∈ G, S ⊆ A) ∧
    (∑ S ∈ G, p ^ S.card) ≤ 1/2

def width (F : Finset (Finset X)) : ℕ :=
  max 2 ((F.filter fun A => ∀ B ∈ F, B ⊆ A → B = A).sup Finset.card)

def claim_1 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (X : Type) [DecidableEq X] [Fintype X] (F : Finset (Finset X)),
    F.Nonempty → F ≠ univ → (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) →
    ∀ pc q : ℝ, pc ∈ Set.Icc 0 1 → mass F pc = 1/2 →
    IsGreatest {p : ℝ | p ∈ Set.Icc 0 1 ∧ cheap F p} q →
    pc ≤ K * q * Real.logb 2 (width F : ℝ)

end Audit.A11121s1
