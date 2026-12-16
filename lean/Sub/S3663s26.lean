import Mathlib
import Audit.A3663
import Audit.A3663s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3663s26

theorem solution : Audit.A3663.claim_26 ↔ Audit.A3663s26.claim_1 := by
  constructor
  · intro hA
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hGP : Audit.A3663.graphGP (fun _ _ => (0 : ZMod 2) : Fin 0 → Fin 0 → ZMod 2) := by
      intro I J hperf
      constructor
      · intro a b hab
        funext i
        exact Fin.elim0 i.1
      · intro w
        exact ⟨0, funext fun i => Fin.elim0 i.1⟩
    have hcontra := hA (ZMod 2) (Fin 0) 0 (fun _ _ => 0) hGP ∅ ∅ ⟨0, by simp [Audit.A3663.nz], by simp [Audit.A3663.unionN, Audit.A3663.nz, Audit.A3663.combine]⟩
    simp only [Finset.card_empty] at hcontra
    intro k h q Γ cvec J μ I hμ hI
    omega
  · intro hB
    have hcontra := hB 0 0 2 (fun _ => ∅) (fun _ _ => 0) ∅ 0 ∅ (by simp) (by simp [Audit.A3663s26.suppVec])
    simp only [Finset.card_empty, Int.cast_zero] at hcontra
    intro K _ _ ι _ _ k C hGP I J hElim
    omega

end Sub.S3663s26
