import Audit.A4030
import Audit.A4030s97

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6103

theorem solution : Audit.A4030.claim_97 ↔ Audit.A4030s97.claim_1 := by
  constructor
  · intro h K _ _ _ b k hk hq
    have a := h K b (k - 1) (by omega)
    dsimp only at a
    rw [show k - 1 + 1 = k by omega,
        show Fintype.card K - 1 - (k - 1) + 1 = Fintype.card K + 1 - k by omega] at a
    exact a
  · intro h K _ _ _ b
    unfold Audit.A4030.listedSymmetryS
    intro i hi
    have a := h K b (i + 1) (by omega) (by omega)
    rw [show Fintype.card K + 1 - (i + 1) = Fintype.card K - 1 - i + 1 by omega] at a
    exact a

end Sub.S6103
