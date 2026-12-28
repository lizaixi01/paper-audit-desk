import Mathlib
import Audit.A3619
import Audit.A3619s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s17

open Audit.A3619 Audit.A3619s17

private def bestPoint {E : Type} [NormedAddCommGroup E] (X : Set E) (u v : E) : Prop :=
  v ∈ X ∧ ∀ z ∈ X, ‖u-v‖ ≤ ‖u-z‖

private theorem nearest {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {u v : E} (h : bestPoint X u v) :
    ‖u - v‖ = ⨅ w : X, ‖u - w.val‖ := by
  haveI : Nonempty X := ⟨⟨v,h.1⟩⟩
  apply le_antisymm (le_ciInf (f := fun w : X => ‖u - w.val‖) fun w => h.2 w.val w.property)
  apply ciInf_le (f := fun w : X => ‖u - w.val‖) _ ⟨v,h.1⟩
  exact ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩

private theorem best {n} {S : Set (EuclideanSpace ℝ (Fin n))} (ne : S.Nonempty)
    (cl : IsClosed S) (cv : Convex ℝ S) (u : EuclideanSpace ℝ (Fin n)) :
    bestPoint S u (proj n S ne cl cv u) := by
  obtain ⟨hv,eq⟩ := Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex ne cl.isComplete cv u)
  refine ⟨hv,fun z hz => ?_⟩
  unfold proj
  rw [eq]
  apply ciInf_le (f := fun w : S => ‖u - w.val‖) _ ⟨z,hz⟩
  exact ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩

private theorem uniq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (cv : Convex ℝ X) {u v w : E} (a : bestPoint X u v) (b : bestPoint X u w) :
    v = w := by
  have av := (norm_eq_iInf_iff_real_inner_le_zero cv a.1).mp (nearest a) w b.1
  have bw := (norm_eq_iInf_iff_real_inner_le_zero cv b.1).mp (nearest b) v a.1
  have neg : inner ℝ (v-w) (v-w) ≤ 0 := by
    have eq : v-w = (u-w) - (u-v) := by abel
    calc
      _ = inner ℝ ((u-w) - (u-v)) (v-w) := by rw [← eq]
      _ ≤ 0 := by
        rw [inner_sub_left]
        rw [← neg_sub v w,inner_neg_right] at av
        linarith
  rw [real_inner_self_eq_norm_sq] at neg
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v-w)]))

private theorem edges {m} (a : ℕ → Fin m → Fin m → ℝ) :
    infEdge a = InfiniteEdge m a := by
  funext j i
  apply propext
  constructor
  · intro h N
    obtain ⟨k,hk,hN⟩ := h.exists_gt N
    exact ⟨k,hN.le,hk⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨k,hN,hk⟩ := h (N+1)
    exact ⟨k,hk,hN⟩

theorem solution : Audit.A3619.claim_17 ↔ Audit.A3619s17.claim_1 := by
  constructor
  · rintro H m n hm X a x w hX ⟨z,hz⟩ wr ⟨nn,r,c⟩ g bd ⟨_,hw,hp⟩ i
    have out := H n m hm X (fun j => (hX j).1) (fun j => (hX j).2.1)
      (fun j => (hX j).2.2) a x w (AuxiliarySequence w) ⟨z,Set.mem_iInter.mpr hz⟩ hw
      (fun k => funext fun j => uniq (hX j).2.2 (hp k j)
        (best (hX j).1 (hX j).2.1 (hX j).2.2 (w k j))) (fun _ => rfl)
      wr nn r c (by rw [edges]; exact g) (by rw [edges]; exact bd)
    exact ⟨out.1 i,out.2 i⟩
  · rintro H n m hm X ne cl cv a x w y ⟨z,hz⟩ hw hx hy ⟨η,p,t,d,u⟩ nn r c g ⟨B,pos,bd⟩
    let b := fun k => a (k+1)
    have forever : infEdge a = InfiniteEdge m b := by
      rw [edges]
      funext j i
      apply propext
      constructor
      · intro h N
        obtain ⟨k,hk,hv⟩ := h (N+1)
        refine ⟨k-1,by omega,?_⟩
        unfold b
        rwa [Nat.sub_add_cancel (by omega)]
      · intro h N
        obtain ⟨k,hk,hv⟩ := h N
        exact ⟨k+1,by omega,hv⟩
    rw [forever] at g bd
    have bounded : BoundedIntercommunication m b := by
      refine ⟨B,pos,?_⟩
      intro j i hij k
      obtain ⟨l,lo,hi,ht⟩ := bd j i hij (k+1)
      refine ⟨l-1,by omega,by omega,?_⟩
      unfold b
      rwa [Nat.sub_add_cancel (by omega)]
    have hp (k j) : IsProjection n (X j) (w k j) (x (k+1) j) := by
      rw [hx k]
      exact best (ne j) (cl j) (cv j) _
    have out := H m n hm X b (fun k => x (k+1)) (fun k => w (k+1))
      (fun i => ⟨ne i,cl i,cv i⟩) ⟨z,Set.mem_iInter.mp hz⟩
      ⟨η,p,t,fun k => d (k+1),fun k => u (k+1)⟩
      ⟨fun k => nn (k+1),fun k => r (k+1),fun k => c (k+1)⟩ g bounded
      ⟨fun k j => (hp k j).1,fun k => hw (k+1),fun k => hp (k+1)⟩
    rw [funext hy]
    exact ⟨fun i => (Filter.tendsto_add_atTop_iff_nat 1).mp (out i).1,
      fun i => (Filter.tendsto_add_atTop_iff_nat 1).mp (out i).2⟩

end Sub.S3619s17
