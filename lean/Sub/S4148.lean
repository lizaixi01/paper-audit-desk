import Mathlib
import Audit.A4068
import Audit.A4068s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4148

theorem solution : Audit.A4068.claim_16 ↔ Audit.A4068s16.claim_1 := by
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s16.ksets n k := by
    intro n k F
    rfl
  have hC : ∀ F G, Audit.A4068.crossX F G ↔ Audit.A4068s16.isCross F G := by
    intro F G
    unfold Audit.A4068.crossX Audit.A4068s16.isCross
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  unfold Audit.A4068.claim_16 Audit.A4068s16.claim_1
  constructor
  · intro H n a b ha han hb hbn F G hF hG hFG
    exact H n a b ha han hb hbn F G ((hU n a F).mpr hF) ((hU n b G).mpr hG) ((hC F G).mpr hFG)
  · intro H n a b ha han hb hbn F G hF hG hFG
    exact H n a b ha han hb hbn F G ((hU n a F).mp hF) ((hU n b G).mp hG) ((hC F G).mp hFG)

end Sub.S4148
