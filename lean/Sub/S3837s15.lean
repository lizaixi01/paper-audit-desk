import Mathlib
import Audit.A3837
import Audit.A3837s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3837s15

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private theorem rest_membership (w u : V) :
    u ∈ Audit.A3837.restV G univ w ↔ u ≠ w ∧ ¬ G.Adj w u := by
  unfold Audit.A3837.restV
  rw [Finset.mem_sdiff, and_iff_right (mem_univ u), Audit.A3837.closed_mem,
    and_iff_right (mem_univ u), not_or]

private theorem layer_agrees (w : V) :
    Audit.A3837.layer2 G univ w = univ.filter (fun u => G.dist w u = 2) := by
  ext u
  have hdist : G.dist w u = 2 ↔ G.edist w u = 2 := ENat.toNat_eq_iff (Nat.succ_ne_zero 1)
  rw [Audit.A3837.layer2_mem, rest_membership, Finset.mem_filter,
    and_iff_right (mem_univ u), hdist, G.edist_eq_two_iff]
  constructor
  · rintro ⟨⟨hne,hno⟩,v,hv,hu⟩
    exact ⟨hne.symm,hno,v, G.mem_commonNeighbors.mpr
      ⟨((Audit.A3837.nb_mem G).mp hv).2,hu⟩⟩
  · rintro ⟨hne,hno,v,hv⟩
    obtain ⟨hw,hu⟩ := G.mem_commonNeighbors.mp hv
    exact ⟨⟨hne.symm,hno⟩,v,(Audit.A3837.nb_mem G).mpr ⟨mem_univ _,hw⟩,hu⟩

variable [DecidableRel G.Adj]

private theorem degree_agrees (v : V) : Audit.A3837.deg G univ v = G.degree v := by
  have hnb : Audit.A3837.nb G univ v = G.neighborFinset v := by
    ext u
    rw [Audit.A3837.nb_mem, and_iff_right (mem_univ u), SimpleGraph.mem_neighborFinset]
  unfold Audit.A3837.deg
  rw [hnb, SimpleGraph.card_neighborFinset_eq_degree]

private theorem degrees_max (w : V) :
    Audit.A3837.maximumAt G univ w ↔ ∀ v, G.degree v ≤ G.degree w := by
  unfold Audit.A3837.maximumAt
  constructor
  · intro h v
    rw [← degree_agrees G v, ← degree_agrees G w]
    exact h.2 v (mem_univ v)
  · intro h
    exact ⟨mem_univ _,fun v _ => by rw [degree_agrees G v,degree_agrees G w]; exact h v⟩

private theorem after_agrees (w : V) (p : ℝ) :
    Audit.A3837.afterL G univ w p =
      ∏ v ∈ univ.filter (fun v => G.dist w v = 1),
        ((G.degree v : ℝ) * p + 1) ^ (1 / (G.degree v : ℝ)) := by
  unfold Audit.A3837.afterL
  have hc : Audit.A3837.nb G univ w = univ.filter (fun v => G.dist w v = 1) := by
    ext v
    rw [Audit.A3837.nb_mem, Finset.mem_filter,
      and_iff_right (mem_univ v), and_iff_right (mem_univ v)]
    exact G.dist_eq_one_iff_adj.symm
  exact Finset.prod_congr hc fun v _ => by
    rw [degree_agrees G v] <;> rfl

private theorem remaining_count (w u : V) (hu : G.dist w u = 2) (R : V → Prop)
    [DecidablePred R] (hR : ∀ v, R v ↔ ¬ G.Adj w v) :
    Audit.A3837.deg G (Audit.A3837.restV G univ w) u = ((G.neighborFinset u).filter R).card := by
  have he : G.edist w u = 2 := (ENat.toNat_eq_iff (Nat.succ_ne_zero 1)).mp hu
  have hn := (G.edist_eq_two_iff.mp he).2.1
  unfold Audit.A3837.deg
  congr 1
  ext v
  rw [Audit.A3837.nb_mem, rest_membership, Finset.mem_filter, SimpleGraph.mem_neighborFinset, hR]
  exact ⟨fun ⟨⟨_,hv⟩,ha⟩ => ⟨ha,hv⟩, fun ⟨ha,hv⟩ =>
    ⟨⟨fun e => hn (e ▸ ha.symm),hv⟩,ha⟩⟩

set_option maxHeartbeats 100000 in
private theorem ratios_agree (w : V) (p : ℝ) :
    (∏ v ∈ Audit.A3837.layer2 G univ w,
        Audit.A3837.rootL p (Audit.A3837.deg G (Audit.A3837.restV G univ w) v + 1) /
          Audit.A3837.rootL p (Audit.A3837.deg G univ v + 1)) =
    ∏ v ∈ univ.filter (fun v => G.dist w v = 2),
        (((Audit.A3837s15.fcount G w v : ℝ) + 1) * p + 1) ^ (1 / ((Audit.A3837s15.fcount G w v : ℝ) + 1)) /
        (((G.degree v : ℝ) + 1) * p + 1) ^ (1 / ((G.degree v : ℝ) + 1)) := by
  refine Finset.prod_congr (layer_agrees G w) fun v hv => ?_
  unfold Audit.A3837s15.fcount
  rw [remaining_count G w v (Finset.mem_filter.mp hv).2 _ (fun _ => Iff.rfl), degree_agrees G v] <;> rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3837.claim_15 ↔ Audit.A3837s15.claim_1 := by
  unfold Audit.A3837.claim_15 Audit.A3837s15.claim_1
  constructor
  · intro first V _ _ G _ w p hconn hp hmax
    letI : Nonempty V := ⟨w⟩
    have connected : G.Connected := ⟨hconn⟩
    have h := first V G connected w p ((degrees_max G w).mpr hmax) hp
    rw [after_agrees, ratios_agree, degree_agrees] at h
    exact h
  · intro second V _ _ G hconn w p hmax hp
    classical
    rw [after_agrees, ratios_agree, degree_agrees]
    exact second G w p hconn.preconnected hp ((degrees_max G w).mp hmax)

end Sub.S3837s15
