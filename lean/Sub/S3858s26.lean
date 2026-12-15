import Mathlib
import Audit.A3858
import Audit.A3858s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3858s26

theorem solution : Audit.A3858.claim_26 ↔ Audit.A3858s26.claim_1 := by
  constructor
  · intro hA k h q Γ cvec J μ I hμ hI
    have hGP : Audit.A3858.graphGP (fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) := by
      intro I J hperf
      refine ⟨fun a b _ => funext fun j => Fin.elim0 j.1, fun b => ⟨0, funext fun i => Fin.elim0 i.1⟩⟩
    have helim : Audit.A3858.eliminated (fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) ∅ ∅ := by
      refine ⟨0, by simp [Audit.A3858.nz], by simp [Audit.A3858.unionN, Audit.A3858.nz, Audit.A3858.combine]⟩
    have hle := hA (ZMod 2) (Fin 0) 0 (fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) hGP ∅ ∅ helim
    simp only [Finset.card_empty] at hle
    omega
  · intro hB K _ _ ι _ _ k C hGP I J helim
    have hle := hB 0 0 2 (fun _ => (∅ : Finset (Fin 0))) (fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) ∅ (fun _ => (0 : ZMod 2)) ∅ (by simp) (by simp [Audit.A3858s26.suppVec])
    simp only [Finset.card_empty, Int.cast_zero] at hle
    omega

end Sub.S3858s26
