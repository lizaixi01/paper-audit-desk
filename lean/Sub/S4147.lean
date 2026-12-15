import Mathlib
import Audit.A4068
import Audit.A4068s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4147

theorem solution : Audit.A4068.claim_1 ↔ Audit.A4068s1.claim_1 := by
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s1.ksets n k := by
    intro n k F
    rfl
  have hM : ∀ F, Audit.A4068.meetsFam F ↔ Audit.A4068s1.isInter F := by
    intro F
    unfold Audit.A4068.meetsFam Audit.A4068s1.isInter
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  unfold Audit.A4068.claim_1 Audit.A4068s1.claim_1
  constructor
  · intro H n k hk hn F hF hI
    exact H n k hk hn F ((hU n k F).mpr hF) ((hM F).mpr hI)
  · intro H n k hk hn F hF hM'
    exact H n k hk hn F ((hU n k F).mp hF) ((hM F).mp hM')

end Sub.S4147
