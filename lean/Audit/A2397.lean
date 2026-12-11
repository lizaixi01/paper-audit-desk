import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace Audit.A2397

def ordinalLe : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some m, some n => m ≤ n

def claim_1 : Prop :=
  ∃ d : Option Nat → Option Nat → ℝ,
    (∀ x y, 0 ≤ d x y) ∧
    (∀ x y, ordinalLe x y → d x y = 0) ∧
    (∀ (x : Option Nat) (y : Nat), ¬ ordinalLe x (some y) → (y:ℝ) * d x (some y) = 1) ∧
    (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ x y, (d x y = 0 ∧ d y x = 0) ↔ x = y)

theorem refute_claim_1 : ¬ claim_1 := by
  rintro ⟨d,_,_,branch,_,_⟩
  have neq : ¬ ordinalLe (some 1) (some 0) := by simp [ordinalLe]
  have eq := branch (some 1) 0 neq
  simp at eq

end Audit.A2397
