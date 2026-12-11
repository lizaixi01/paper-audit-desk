import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2224

def printedSumAt (n : ℕ) (d s : ℕ → ℚ) : ℚ :=
  (1/((n+1 : ℕ) : ℚ))*((List.range n).map (fun m => ((m+1 : ℕ) : ℚ)*d m*s (m+1))).sum

def claim_1 : Prop := ∀ d s : ℕ → ℚ,
  (1:ℚ)^0 / (0+1)^1 = printedSumAt 0 d s

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have h0 := h (fun _ => 1) (fun _ => 1)
  norm_num [printedSumAt] at h0

end Audit.A2224
