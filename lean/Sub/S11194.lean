import Audit.A11125
import Audit.A11125s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11194

theorem solution : Audit.A11125.claim_1 ↔ Audit.A11125s1.claim_1 := by
  classical
  constructor
  · intro h V _ H _ t d hs
    let e := Fintype.equivFin V
    obtain ⟨G, ⟨f⟩⟩ :
        ∃ G : SimpleGraph (Fin (Fintype.card V)), Nonempty (SimpleGraph.Iso H G) :=
      ⟨H.comap e.symm, ⟨(SimpleGraph.Iso.comap e.symm H).symm⟩⟩
    obtain ⟨c, hc⟩ := h (Fintype.card V) t H.maxDegree G f.maxDegree_eq.symm d hs
    refine ⟨fun w => c (f w), fun v => ?_⟩
    refine le_trans (le_of_eq ?_) (hc (f v))
    apply Finset.card_equiv f.toEquiv
    intro w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact and_congr (f.map_adj_iff (v := v) (w := w)).symm Iff.rfl
  · intro h n t Δ H hm d hs
    subst Δ
    exact h (Fin n) H t d hs

end Sub.S11194
