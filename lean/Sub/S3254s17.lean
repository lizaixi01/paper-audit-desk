import Mathlib
import Audit.A3254
import Audit.A3254s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3254s17

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3254.claim_17 ↔ Audit.A3254s17.claim_1 := by
  unfold Audit.A3254.claim_17 Audit.A3254s17.claim_1 Audit.A3254.incidences Audit.A3254s17.incidences Audit.A3254.IsLine Audit.A3254s17.IsLine
  constructor
  · intro h F _ P L m n hp hl hline hm hn h1 h2
    subst m n
    have hresult := h F hp.toFinset hl.toFinset (fun l hmem => hline l (hl.mem_toFinset.mp hmem))
    rw [← Set.ncard_eq_toFinset_card P hp, ← Set.ncard_eq_toFinset_card L hl] at hresult
    simpa only [Set.Finite.mem_toFinset] using hresult h1 h2
  · intro h F _ P L hline h1 h2
    exact h F (↑P : Set (F × F)) (↑L : Set (Set (F × F))) P.card L.card P.finite_toSet L.finite_toSet hline (Set.ncard_coe_finset P) (Set.ncard_coe_finset L) h1 h2

end Sub.S3254s17
