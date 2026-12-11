import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A2225

def threshold (s t : ℚ) := s+s*(s-1)*(t-1)+t
def writtenCoefficient (s t : ℚ) := s+(s-1)*(t-1)+t

def claim_1 : Prop := ∀ s t n m e : ℚ, 2≤s → s≤t →
  e=(n-threshold s t*m)/2 → n=2*e+writtenCoefficient s t*m

def claim_2 : Prop := ∀ s t n m e : ℚ,
  e=(n-threshold s t*m)/2 → n=2*e+threshold s t*m

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have h8 := h 2 2 8 1 1 (by norm_num) (by norm_num) (by norm_num [threshold])
  norm_num [writtenCoefficient] at h8

theorem prove_claim_2 : claim_2 := by
  intro s t n m e h
  linarith

end Audit.A2225
