import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1853

def ocsFactor : Nat → ℚ
  | 0 => 1
  | 1 => 1
  | k+2 => ocsFactor (k+1) - ocsFactor k / 16

def budget (k : Nat) : ℚ :=
  (1/2)^k * ocsFactor k - (1/2)^(k+1) * ocsFactor (k+1)

def prefixTotal (d : Nat → ℚ) : Nat → ℚ
  | 0 => 0
  | k+1 => prefixTotal d k + d k

def feasible (d b : Nat → ℚ) (objective : ℚ) : Prop :=
  ∀ k, d k + b k / 2 ≤ budget k ∧
    objective ≤ prefixTotal d k + b k ∧ b (k+1) ≤ b k ∧
    0 ≤ d k ∧ 0 ≤ b k

def claim_1 : Prop :=
  ∃ d b : Nat → ℚ, feasible d b (505/1000)

end Audit.A1853
