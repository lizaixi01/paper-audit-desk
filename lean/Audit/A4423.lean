import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4423

/-- Lemma 17.3: rooted tree hook-length formula for increasing labelings. -/
inductive RTree : Type
| node : List RTree → RTree

def rtSize : RTree → ℕ
| .node cs => (cs.map rtSize).sum + 1

def rtHook : RTree → ℕ
| .node cs => rtSize (.node cs) * (cs.map rtHook).prod

def multinomL : List ℕ → ℕ
| [] => 1
| a :: as => (a + as.sum).choose a * multinomL as

def rtNum : RTree → ℕ
| .node cs => multinomL (cs.map rtSize) * (cs.map rtNum).prod

def claim_1 : Prop := ∀ T : RTree, (rtNum T : ℚ) = (rtSize T).factorial / rtHook T

end Audit.A4423
