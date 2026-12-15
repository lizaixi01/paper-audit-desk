import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s105

inductive HasQuantumCode : ℕ → ℕ → ℕ → Prop
  | mk (n k d : ℕ) : HasQuantumCode n k d

def claim_1 : Prop :=
  ¬ HasQuantumCode 7 0 4 ∧
  ¬ HasQuantumCode 15 4 5 ∧
  ¬ HasQuantumCode 15 7 4 ∧
  ¬ HasQuantumCode 16 8 4 ∧
  ¬ HasQuantumCode 19 3 3 ∧
  ¬ HasQuantumCode 22 14 4 ∧
  ¬ HasQuantumCode 25 0 10

end Audit.A3807s105
