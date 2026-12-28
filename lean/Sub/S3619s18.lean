import Mathlib
import Audit.A3619
import Audit.A3619s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s18

open Audit.A3619 Audit.A3619s18

private def bestPoint {E : Type} [NormedAddCommGroup E] (X : Set E) (u v : E) : Prop :=
  v ∈ X ∧ ∀ z ∈ X, ‖u-v‖ ≤ ‖u-z‖

private theorem nearest {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {u v : E} (h : bestPoint X u v) :
    ‖u - v‖ = ⨅ w : X, ‖u - w.val‖ := by
  have : Nonempty X := ⟨⟨v,h.1⟩⟩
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

private def frequent {m} (a : ℕ → Fin m → Fin m → ℝ) (i j : Fin m) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < a k j i

private theorem edges {m} (a : ℕ → Fin m → Fin m → ℝ) :
    infEdge a = frequent a := by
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

theorem solution : Audit.A3619.claim_18 ↔ Audit.A3619s18.claim_1 := by
  constructor
  · intro H n m _ _ X hX hz a wr st c g bd x _ hp
    let w := fun k i => ∑ j, a k i j • x k j
    obtain ⟨z,mem,u,v⟩ := H n m X (fun i => (hX i).1) (fun i => (hX i).2.1)
      (fun i => (hX i).2.2) a x w hz (fun _ _ => rfl)
      (fun k => funext fun i => uniq (hX i).2.2 (hp k i)
        (best (hX i).1 (hX i).2.1 (hX i).2.2 (w k i))) wr
      (fun k i => (st k i).1) (fun k i => (st k i).2) c
      (by rw [edges]; exact g) (by rw [edges]; exact bd)
    exact ⟨z,mem,fun i => ⟨u i,v i⟩⟩
  · rintro H n m X ne cl cv a x w ⟨z,hz⟩ hw hx ⟨η,p,t,d,u⟩ nn r c g ⟨B,pos,bd⟩
    by_cases hm : m = 0
    · subst m
      exact ⟨z,hz,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    by_cases hd : n = 0
    · subst n
      have aux (f : ℕ → Fin m → EuclideanSpace ℝ (Fin 0)) (i) :
          Filter.Tendsto (fun k => ‖f k i - z‖) Filter.atTop (nhds 0) := by
        have eq : (fun k => ‖f k i - z‖) = fun _ => (0:ℝ) := by
          funext k
          simp [Subsingleton.elim (f k i) z]
        rw [eq]
        exact tendsto_const_nhds
      exact ⟨z,hz,aux x,aux w⟩
    let b := fun k => a (k+1)
    have forever : infEdge a = frequent b := by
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
    have bounded : ∃ B, 1 ≤ B ∧ ∀ i j, frequent b i j → ∀ k, ∃ l, k ≤ l ∧ l < k+B ∧ 0 < b l j i := by
      refine ⟨B,pos,?_⟩
      intro j i hij k
      obtain ⟨l,lo,hi,ht⟩ := bd j i hij (k+1)
      refine ⟨l-1,by omega,by omega,?_⟩
      unfold b
      rwa [Nat.sub_add_cancel (by omega)]

    have hp (k j) : claimProj (X j) (w k j) (x (k+1) j) := by
      rw [hx k]
      exact best (ne j) (cl j) (cv j) _
    obtain ⟨v,hv,out⟩ := H n m (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hm)
      X (fun i => ⟨ne i,cl i,cv i⟩) ⟨z,hz⟩ b
      ⟨η,p,t,fun k => d (k+1),fun k => u (k+1)⟩
      (fun k i => ⟨nn (k+1) i,r (k+1) i⟩) (fun k => c (k+1)) g bounded
      (fun k => x (k+1)) (fun k i => (hp k i).1)
      (fun k i => by simpa only [hw,b] using hp (k+1) i)
    refine ⟨v,hv,fun i => (Filter.tendsto_add_atTop_iff_nat 1).mp (out i).1,?_⟩
    intro i
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    simp only [hw]
    exact (out i).2

end Sub.S3619s18
