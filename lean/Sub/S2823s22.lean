import Mathlib
import Audit.A2823
import Audit.A2823s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s22

private theorem dual_agrees {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Audit.A2823.delsarteDual C = Audit.A2823s22.dualCode C := by
  apply Submodule.ext
  intro M
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_22 ↔ Audit.A2823s22.claim_1 := by
  unfold Audit.A2823.claim_22 Audit.A2823s22.claim_1
  constructor
  · intro first q _ F _ _ _ k m hk hm C h
    rw [← dual_agrees C]
    exact first F k m hk hm C h
  · intro second F _ _ k m hk hm C h
    obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
    rw [dual_agrees C]
    exact second (Fintype.card F) ⟨p,n,hp,n.prop,hcard⟩ F rfl k m hk hm C h

end Sub.S2823s22
