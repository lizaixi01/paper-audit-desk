import Mathlib
import Audit.A3613
import Audit.A3613s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s26

open Audit.A3613 Audit.A3613s26 Finset

set_option maxHeartbeats 100000 in
theorem indep_bridge (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    nIS G = indepCount G := by
  classical
  unfold nIS indepCount indepSets
  refine Finset.card_bij' (fun A _ => Finset.univ.filter (fun v => A v=true))
    (fun S _ v => if v∈S then true else false) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hA ⊢
    intro u hu v hv hne hadj
    exact hA u v hadj hu hv
  · intro S hS
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hS ⊢
    intro u v hadj hu hv
    have hu' : u∈S := by simpa only [ite_eq_left_iff,Bool.false_eq_true,imp_false,not_not] using hu
    have hv' : v∈S := by simpa only [ite_eq_left_iff,Bool.false_eq_true,imp_false,not_not] using hv
    exact hS u hu' v hv' (G.ne_of_adj hadj) hadj
  · intro A hA
    funext v
    cases h : A v <;> simp [h]
  · intro S hS
    ext v
    simp

set_option maxHeartbeats 100000 in
theorem deg_bridge (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg G v = G.degree v := by
  classical
  have he : deg G v = ∑ w : V, if G.Adj v w then 1 else 0 := by
    unfold deg
    apply Finset.sum_congr rfl
    intro w hw
    by_cases h : G.Adj v w
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
  rw [he,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,← G.card_neighborSet_eq_degree,Fintype.card_subtype]
  rfl

set_option maxHeartbeats 100000 in
theorem factor_bridge (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (h : G.Adj u v) :
    edgeVal (deg G u) (deg G v) = edgeFactor G s(u,v) := by
  rw [deg_bridge V G,deg_bridge V G]
  unfold edgeVal edgeFactor
  change _ = ((∑ w ∈ s(u,v).toFinset, (2 : ℝ) ^ G.degree w)-1)^
    ((1 : ℝ)/(∏ w ∈ s(u,v).toFinset, (G.degree w:ℝ)))
  rw [Sym2.toFinset_mk_eq,Finset.sum_insert (by simpa using G.ne_of_adj h),Finset.sum_singleton,
    Finset.prod_insert (by simpa using G.ne_of_adj h),Finset.prod_singleton]

set_option maxHeartbeats 100000 in
theorem edgeprod_bridge (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeProduct G = ∏ e ∈ G.edgeFinset, edgeFactor G e := by
  classical
  let e := Fintype.equivFin V
  have he : edgeProduct G = ∏ j : V, ∏ i : V, if G.Adj i j ∧ e i < e j then edgeVal (deg G i) (deg G j) else 1 := by
    unfold edgeProduct
    apply Finset.prod_congr rfl
    intro j hj
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : G.Adj i j ∧ e i < e j
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
  rw [he]
  rw [← Finset.prod_product (Finset.univ : Finset V) (Finset.univ : Finset V)
    (fun p => if G.Adj p.2 p.1 ∧ e p.2 < e p.1 then edgeVal (deg G p.2) (deg G p.1) else 1),
    Finset.univ_product_univ,← Finset.prod_filter]
  refine Finset.prod_bij (fun p _ => s(p.2,p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.1
  · intro p hp q hq he
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Prod.ext h2 h1
    · have hp' := (Finset.mem_filter.mp hp).2.2
      have hq' := (Finset.mem_filter.mp hq).2.2
      rw [← h1,← h2] at hq'
      exact absurd (lt_trans hp' hq') (lt_irrefl _)
  · intro f hf
    induction f using Sym2.inductionOn with
    | hf u v =>
      have ha : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hf
      have hne : e u ≠ e v := fun h => G.ne_of_adj ha (e.injective h)
      rcases lt_or_gt_of_ne hne with hl|hl
      · exact ⟨(v,u),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hl⟩,rfl⟩
      · refine ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.symm,hl⟩,?_⟩
        exact Sym2.eq_swap
  · intro p hp
    exact factor_bridge V G p.2 p.1 (Finset.mem_filter.mp hp).2.1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3613.claim_26 ↔ Audit.A3613s26.claim_1 := by
  classical
  unfold Audit.A3613.claim_26 Audit.A3613s26.claim_1
  constructor
  · intro h V inst deq G adj hp
    have he := h V G (fun v => by rw [deg_bridge V G]; exact Nat.pos_of_ne_zero (hp v))
    rw [indep_bridge,edgeprod_bridge] at he
    exact he
  · intro h V inst G hp
    letI : DecidableRel G.Adj := Classical.decRel _
    have he := h V G (fun v => by rw [← deg_bridge V G]; exact (hp v).ne')
    rw [indep_bridge,edgeprod_bridge]
    exact he

end Sub.S3613s26
