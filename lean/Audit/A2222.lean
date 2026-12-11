import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2222

def projectedBlockEntry (n : ℕ) (p q i j : ℕ) : ℚ :=
  (if p=q then (if i=j then (n:ℚ) else 0)+((n:ℚ)-1)
   else (if i=j then (n:ℚ) else 0)-1) / (n:ℚ)^2

def claim_1 : Prop := ∀ n p q i j : ℕ, 2≤n → p<n → q<n → i<n → j<n →
  projectedBlockEntry n p q i j ∈ [2*(n:ℚ)-1,(n:ℚ)-1,-1]

def claim_2 : Prop := projectedBlockEntry 3 0 0 0 0 = 5/9 ∧
  projectedBlockEntry 3 0 0 0 1 = 2/9 ∧ projectedBlockEntry 3 0 1 0 1 = -1/9

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have bad := h 3 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [projectedBlockEntry] at bad

theorem prove_claim_2 : claim_2 := by
  norm_num [claim_2,projectedBlockEntry]

end Audit.A2222
