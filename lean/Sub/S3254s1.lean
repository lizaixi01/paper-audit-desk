import Mathlib
import Audit.A3254
import Audit.A3254s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3254s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3254.claim_1 ↔ Audit.A3254s1.claim_1 := by
  unfold Audit.A3254.claim_1 Audit.A3254s1.claim_1 Audit.A3254.incidences Audit.A3254s1.incidences Audit.A3254.IsLine Audit.A3254s1.IsLine
  constructor
  · intro h F _ P L m n hp hl hline hm hn
    subst m n
    have hresult := h F hp.toFinset hl.toFinset (fun l hmem => hline l (hl.mem_toFinset.mp hmem))
    simpa only [Set.Finite.mem_toFinset, ← Set.ncard_eq_toFinset_card P hp, ← Set.ncard_eq_toFinset_card L hl] using hresult
  · intro h F _ P L hline
    exact h F (↑P : Set (F × F)) (↑L : Set (Set (F × F))) P.card L.card P.finite_toSet L.finite_toSet hline (Set.ncard_coe_finset P) (Set.ncard_coe_finset L)

end Sub.S3254s1
