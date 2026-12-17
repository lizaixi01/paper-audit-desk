import Mathlib
import Audit.A3825
import Audit.A3825s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3825s17

open Finset Matrix
open scoped ComplexOrder MatrixOrder

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3825.claim_17 ↔ Audit.A3825s17.claim_1 := by
  unfold Audit.A3825.claim_17 Audit.A3825.bsPrintedMixedFidelityIdenticalOne
    Audit.A3825.bsDensity Audit.A3825.bsPrintedMixedFidelity Audit.A3825s17.claim_1
  constructor
  · intro first d ρ htr hpos
    change ((CFC.sqrt ρ * (ρ * CFC.sqrt ρ)).trace.re) ^ 2 = 1
    rw [← Matrix.mul_assoc]
    exact first d ρ ⟨hpos,htr⟩
  · intro second d ρ ⟨hpos,htr⟩
    rw [Matrix.mul_assoc]
    exact second d ρ htr hpos

end Sub.S3825s17
