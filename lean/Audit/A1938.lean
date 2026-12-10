import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1938

def branchPrice (d : ℚ) : ℚ := 1/d^2

def cycleRoute (d : ℚ) (direct : Bool) : ℚ :=
  if direct then 1+branchPrice d else d+1

def cycleTree (d : ℚ) (omitDirect : Bool) : ℚ :=
  if omitDirect then d+1 else d+1+branchPrice d

def offlineTree (d : ℚ) (direct : Bool) : ℚ :=
  d*branchPrice d + cycleRoute d direct

def onlineCost (d : ℚ) : ℚ :=
  cycleTree d true + d*branchPrice d

def claim_1 : Prop :=
  ∀ d : ℚ, 1 ≤ d →
    (∀ choice, cycleTree d true ≤ cycleTree d choice) ∧
    (∀ choice, offlineTree d true ≤ offlineTree d choice) ∧
    offlineTree d true = 1+(d+1)/d^2 ∧
    onlineCost d = d+1+1/d ∧
    onlineCost d = d*offlineTree d true

end Audit.A1938
