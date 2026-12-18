import Audit.A3818
import Audit.A3818s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3818s33

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3818.claim_33 ↔ Audit.A3818s33.claim_1 := by
  have dim (L : ℕ) [NeZero L] (code : Fin 18) :
      Audit.A3818.haahGenLogicalDimension code L = Audit.A3818s33.ccLogicalQubits L code := by
    unfold Audit.A3818.haahGenLogicalDimension Audit.A3818s33.ccLogicalQubits
      Audit.A3818.haahStabilizer Audit.A3818s33.ccStabilizer
    have e : {O : Audit.A3818s33.PauliConfiguration L |
        ∃ (g : Fin 2) (u : Audit.A3818s33.Site L),
          O = Audit.A3818.haahTranslatedSeed (Audit.A3818.haahCubicSeed code g) u} =
        Set.range (fun p : Fin 2 × Audit.A3818s33.Site L =>
          Audit.A3818s33.ccTranslate L code p.1 p.2) := by
      ext O
      constructor
      · rintro ⟨g,u,h⟩
        exact ⟨(g,u),h.symm⟩
      · rintro ⟨⟨g,u⟩,h⟩
        exact ⟨g,u,h.symm⟩
    rw [e]
  unfold Audit.A3818.claim_33 Audit.A3818.haahVIPeriodicLowerBoundPrinted Audit.A3818s33.claim_1
  constructor
  · intro h L hL code
    letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
    rw [← dim L code]
    exact h L code
  · intro h L _ code
    rw [dim L code]
    exact h L (Nat.pos_of_ne_zero (NeZero.ne L)) code

end Sub.S3818s33
