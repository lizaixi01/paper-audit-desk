import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s17

open Finset Matrix
open scoped ComplexOrder MatrixOrder

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ), ρ.trace = 1 → ρ.PosSemidef →
    let S := CFC.sqrt ρ
    ((∑ i : Fin d, (S * (ρ * S)) i i).re) ^ 2 = 1

end Audit.A3825s17
