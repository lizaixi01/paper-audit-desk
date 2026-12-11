import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace Audit.A2400

abbrev SubdivisionVertex (a b : Nat) := Option (Fin a ⊕ Fin b)

def subdivisionAdj {a b : Nat} :
    SubdivisionVertex a b → SubdivisionVertex a b → Bool
  | none, none => false
  | none, some (.inl i) | some (.inl i), none => i.val == 0
  | none, some (.inr j) | some (.inr j), none => j.val == 0
  | some (.inl i), some (.inr j) | some (.inr j), some (.inl i) =>
      !(i.val == 0 && j.val == 0)
  | _, _ => false

noncomputable def subdivisionMatrix (a b : Nat) :
    Matrix (SubdivisionVertex a b) (SubdivisionVertex a b) ℝ :=
  fun i j => if subdivisionAdj i j then 1 else 0

noncomputable def radius (a b : Nat) : ℝ :=
  sSup {lambda : ℝ | (lambda • 1 - subdivisionMatrix a b).det = 0}

def claim_1 : Prop :=
  ∀ s t n : Nat, 1 ≤ s → s ≤ t → s+t+5 = n →
    let a := (n-1)/2
    let b := n/2
    radius (s+2) (t+2) ≤ radius a b ∧
      (radius a b = radius (s+2) (t+2) ↔ (s,t) = (a,b))

theorem refute_claim_1 : ¬ claim_1 := by
  intro printed
  have caseSeven := printed 1 1 7 (by decide) (by decide) rfl
  have impossible := caseSeven.2.mp (show radius 3 3 = radius 3 3 from rfl)
  exact (by decide : (1,1) ≠ (3,3)) impossible

end Audit.A2400
