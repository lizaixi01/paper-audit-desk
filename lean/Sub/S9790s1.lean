import Mathlib
import Audit.A9790
import Audit.A9790s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9790s1

open Audit.A9790 Audit.A9790s1

theorem matchMax {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : maxDeg G = G.maxDegree := by
  unfold maxDeg
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun v _ => G.degree_le_maxDegree v
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact Finset.le_sup' (fun w => G.degree w) (Finset.mem_univ v)

theorem matchMin {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : minDeg G = G.minDegree := by
  unfold minDeg
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact Finset.inf'_le (fun w => G.degree w) (Finset.mem_univ v)
  · exact Finset.le_inf' _ _ fun v _ => G.minDegree_le_degree v

theorem solution : Audit.A9790.claim_1 ↔ Audit.A9790s1.claim_1 := by
  constructor
  · intro h V f dec ne G adj card irreg sub
    have hir : ¬ ∃ d, ∀ v, G.degree v = d := by
      rintro ⟨d, hd⟩
      exact irreg (fun u v => (hd u).trans (hd v).symm)
    obtain ⟨gap, d, a, ha⟩ := sub
    rw [matchMax, matchMin] at gap
    have miss : G.degree a ≠ d := by
      intro same
      apply hir
      refine ⟨d, fun v => ?_⟩
      by_cases hv : v = a
      · subst v
        exact same
      · exact ha v hv
    rw [matchMax, matchMin]
    exact h V G card hir ⟨gap, a, d, miss, ha⟩
  · intro h V f dec ne G adj card irreg sub
    have hir : ¬ ∀ u v, G.degree u = G.degree v := by
      intro same
      obtain ⟨a⟩ := ne
      exact irreg ⟨G.degree a, fun v => same v a⟩
    obtain ⟨gap, a, d, _, ha⟩ := sub
    have gap' : maxDeg G - minDeg G = 1 := by rw [matchMax, matchMin, gap]
    have bound := h V G card hir ⟨gap', d, a, ha⟩
    rw [matchMax, matchMin] at bound
    exact bound

end Sub.S9790s1
