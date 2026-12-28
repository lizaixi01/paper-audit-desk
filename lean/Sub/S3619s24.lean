import Mathlib
import Audit.A3619
import Audit.A3619s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s24

open Audit.A3619 Audit.A3619s24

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

private theorem edges {m} (a : ℕ → Fin m → Fin m → ℝ) :
    infEdge a = InfinitelyOftenPositive a := by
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

private theorem feasible {m n} (hm : 0 < m) {X : Set (EuclideanSpace ℝ (Fin n))}
    {Xi : Fin m → Set (EuclideanSpace ℝ (Fin n))} (eq : ∀ i, Xi i = X)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (z) :
    z ∈ OptimalSet Xi f ↔ IsOpt X f z := by
  have e : FeasibleSet Xi = X := by
    ext y
    change (∀ i, y ∈ Xi i) ↔ _
    simp only [eq]
    exact ⟨fun h => h ⟨0,hm⟩,fun h _ => h⟩
  simp only [OptimalSet,Set.mem_setOf_eq,e,IsOpt,ObjectiveSum]

private theorem diverge {α : ℕ → ℝ} (ha : ∀ k, 0 < α k) :
    ¬ Summable α ↔ ∀ M : ℝ, ∃ N, M ≤ ∑ k ∈ Finset.range N, α k := by
  constructor
  · intro h M
    have lim := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (ha i).le)).mp h
    exact (Filter.tendsto_atTop.mp lim M).exists
  · intro h sum
    obtain ⟨n,hn⟩ := h ((∑' k, α k)+1)
    have le : ∑ i ∈ Finset.range n, α i ≤ ∑' i, α i :=
      sum.sum_le_tsum _ (fun i _ => (ha i).le)
    linarith

theorem solution : Audit.A3619.claim_24 ↔ Audit.A3619s24.claim_1 := by
  constructor
  · rintro H m n hm _ Xi X f a α x wr ⟨nn,r,c⟩ g ⟨B,pos,b⟩ cl cv eq cf
        ⟨L,p,bnd⟩ ⟨ini,ha,d,sub,hp⟩ ⟨div,sq⟩ ⟨z,hz⟩
    have oz := (feasible hm eq f z).mp hz
    have ne : X.Nonempty := ⟨z,oz.1⟩
    obtain ⟨v,hv,t⟩ := H n m X ne cl cv f a α x (WeightedEstimate a x) d cf
      ⟨L,p,fun i y mem g => bnd i y g mem⟩ wr nn r c (by rw [edges];exact g)
      ⟨B,pos,by
        rw [edges]
        intro j i hij k
        obtain ⟨l,hl,ht⟩ := b j i hij k
        exact ⟨k+l,by omega,by omega,ht⟩⟩
      ha (fun i => by simpa only [eq] using ini i) (fun _ _ => rfl) sub
      (fun k i => uniq cv (by have hi := hp k i; rw [eq] at hi;exact hi) (best ne cl cv _))
      ((diverge ha).mpr div) sq ⟨z,oz⟩
    exact ⟨v,(feasible hm eq f v).mpr hv,t⟩
  · rintro H n m X ne cl cv f a α x v d cf ⟨L,p,bnd⟩ wr nn r c g ⟨B,pos,b⟩ ha ini hv sub hp div sq ⟨z,hz⟩
    by_cases hm : m = 0
    · subst m
      exact ⟨z,hz,fun i => Fin.elim0 i⟩
    by_cases hd : n = 0
    · subst n
      refine ⟨z,hz,fun i => ?_⟩
      have e : (fun k => ‖x k i - z‖) = fun _ => (0:ℝ) := by
        funext k
        simp [Subsingleton.elim (x k i) z]
      rw [e]
      exact tendsto_const_nhds
    let Xi := fun (_ : Fin m) => X
    have opt := feasible (Nat.pos_of_ne_zero hm) (Xi := Xi) (X := X) (fun _ => rfl) f
    have ev (k i) : WeightedEstimate a x k i = v k i := (hv k i).symm
    rw [edges] at g b
    obtain ⟨w,hw,t⟩ := H m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hd)
      Xi X f a α x wr ⟨nn,r,c⟩ g
      ⟨B,pos,by
        intro j i hij k
        obtain ⟨l,lo,hi,ht⟩ := b j i hij k
        exact ⟨l-k,by omega,by rwa [Nat.add_sub_of_le lo]⟩⟩
      cl cv (fun _ => rfl) cf ⟨L,p,fun i y g mem => bnd i y mem g⟩
      ⟨ini,ha,d,by intro k i;rw [ev];exact sub k i,by
        intro k i
        rw [ev,hp]
        exact best ne cl cv _⟩
      ⟨(diverge ha).mp div,sq⟩ ⟨z,(opt z).mpr hz⟩
    exact ⟨w,(opt w).mp hw,t⟩

end Sub.S3619s24
