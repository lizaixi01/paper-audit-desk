import Audit.A3616
import Audit.A3616s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3616s8

theorem row_space_eq {R G : Type} [CommRing R] [Group G] [Fintype G] [DecidableEq G]
    (v : MonoidAlgebra R G) : Audit.A3616.grCode v = Audit.A3616s8.rowSpace v := by
  unfold Audit.A3616.grCode Audit.A3616s8.rowSpace
  apply congrArg (Submodule.span R)
  congr 1
  funext a b
  exact Audit.A3616.grSigma_apply v a b

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3616.claim_8 ↔ Audit.A3616s8.claim_1 := by
  unfold Audit.A3616.claim_8 Audit.A3616s8.claim_1
  constructor
  · intro h R _ _ _ G _ _ _ v g k
    obtain ⟨p,hp,he⟩ := h R G v g k
    rw [row_space_eq,row_space_eq] at he
    exact ⟨Equiv.ofBijective p hp,he⟩
  · intro h R _ _ _ G _ _ _ v g k
    obtain ⟨p,he⟩ := h R G v g k
    unfold Audit.A3616.grEquivCodes
    rw [row_space_eq,row_space_eq]
    exact ⟨p,p.bijective,he⟩

end Sub.S3616s8
