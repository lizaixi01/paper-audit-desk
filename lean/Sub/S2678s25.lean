import Mathlib
import Audit.A2678
import Audit.A2678s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s25

private theorem sameStable {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    Audit.A2678.realStable p ↔ Audit.A2678s25.isRealStable p := by
  unfold Audit.A2678.realStable Audit.A2678.upper Audit.A2678s25.isRealStable Audit.A2678s25.isStable
  simp only [MvPolynomial.eval₂_eq_eval_map]
  exact Iff.rfl

theorem solution : Audit.A2678.claim_25 ↔ Audit.A2678s25.claim_1 := by
  constructor
  · intro h m p z i hp hz hb
    exact h m p z i ((sameStable p).mpr hp) hz hb
  · intro h m p z i hp hz hb
    exact h m p z i ((sameStable p).mp hp) hz hb

end Sub.S2678s25
