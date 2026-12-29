import Mathlib
import Audit.A3506
import Audit.A3506s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s7

open SimpleGraph Audit.A3506

private theorem sameDegree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    degOf G v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  unfold degOf
  congr 1
  ext i
  simp

theorem solution : Audit.A3506.claim_7 ↔ Audit.A3506s7.claim_1 := by
  constructor
  · intro h V _ T _ _ hT
    classical
    let e := (Fintype.equivFin V).symm
    let G := T.comap e
    let iso : G ≃g T := Iso.comap e T
    have tr : G.IsTree := iso.isTree_iff.mpr hT
    have eq : (∑ v : V, T.degree v) = 2 * Fintype.card V - 2 := by
      rw [← e.sum_comp (fun v => T.degree v)]
      refine Eq.trans ?_ (h (Fintype.card V) G tr)
      apply Finset.sum_congr rfl
      intro v _
      rw [sameDegree]
      exact iso.degree_eq v
    have count := T.sum_degrees_eq_twice_card_edges
    exact ⟨eq.symm.trans count, count.symm⟩
  · intro h n T hT
    classical
    obtain ⟨ha,hb⟩ := h (Fin n) T hT
    rw [Fintype.card_fin] at ha
    simp_rw [sameDegree]
    exact (ha.trans hb).symm

end Sub.S3506s7
