import Mathlib
import Audit.A3304
import Audit.A3304s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3304s6

theorem solution : Audit.A3304.claim_6 ↔ Audit.A3304s6.claim_1 := by
  constructor
  · intro h P instF instPre hanti
    letI : PartialOrder P := { instPre with le_antisymm := hanti }
    letI : DecidableEq P := Classical.decEq P
    obtain ⟨c, hc⟩ := h P
    refine ⟨c, ?_⟩
    intro n f hf
    have hf' : ¬ Audit.A3304.ContainsInduced n f P := by
      intro hbad
      rcases hbad with ⟨φ, hmem, hinj, hrel⟩
      apply hf
      exact ⟨φ, hmem, hinj, fun x y => (hrel x y).symm⟩
    simpa only [Audit.A3304.LubellMass, Audit.A3304s6.lubellMass] using hc n f hf'
  · intro h P instPO instF instDec
    obtain ⟨c, hc⟩ := h P (fun x y hxy hyx => le_antisymm hxy hyx)
    refine ⟨c, ?_⟩
    intro n f hf
    have hf' : ¬ Audit.A3304s6.InducedInFamily P f := by
      intro hbad
      rcases hbad with ⟨ψ, hmem, hinj, hrel⟩
      apply hf
      exact ⟨ψ, hmem, hinj, fun x y => (hrel x y).symm⟩
    simpa only [Audit.A3304.LubellMass, Audit.A3304s6.lubellMass] using hc n f hf'

end Sub.S3304s6
