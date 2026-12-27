import Mathlib
import Audit.A3350
import Audit.A3350s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3350s4

open Classical SimpleGraph Audit.A3350 Audit.A3350s4

theorem degrees {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : graphDegree G v = dg G v := by
  unfold graphDegree dg
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nb]

theorem values {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : randicIndex G = R G := by
  unfold randicIndex R
  congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp_rw [degrees]
  have hs : nb G u = Finset.univ.filter (fun v => G.Adj u v) := by
    ext w
    simp only [mem_nb, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hs, Finset.sum_filter]

theorem connectivity {V : Type} (G : SimpleGraph V) : isConnected G ↔ G.Connected := by
  rw [SimpleGraph.connected_iff, and_comm]
  unfold isConnected SimpleGraph.Preconnected
  simp_rw [SimpleGraph.reachable_iff_reflTransGen]

theorem solution : Audit.A3350.claim_4 ↔ Audit.A3350s4.claim_1 := by
  constructor
  · intro h V f e G a n d D hd _ lt hcard conn hmin hmax
    subst n
    unfold HasMinDegree at hmin
    unfold HasMaxDegree at hmax
    simp_rw [degrees] at hmin hmax
    rw [values]
    exact h V G d D hd lt ((connectivity G).mp conn) hmin.1 hmax.1 hmin.2 hmax.2
  · intro h V f e G d D hd lt conn lower upper mind maxd
    have hmin : HasMinDegree G d := by
      unfold HasMinDegree
      simp_rw [degrees]
      exact ⟨lower, mind⟩
    have hmax : HasMaxDegree G D := by
      unfold HasMaxDegree
      simp_rw [degrees]
      exact ⟨upper, maxd⟩
    rw [← values]
    exact h V G _ d D hd (hd.trans lt) lt rfl ((connectivity G).mpr conn) hmin hmax

end Sub.S3350s4
