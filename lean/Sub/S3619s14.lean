import Mathlib
import Audit.A3619
import Audit.A3619s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s14

open Audit.A3619 Audit.A3619s14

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

private theorem project {n} {S : Set (EuclideanSpace ℝ (Fin n))}
    (ne : S.Nonempty) (cl : IsClosed S) (cv : Convex ℝ S) (u : EuclideanSpace ℝ (Fin n)) :
    setProj S u = proj n S ne cl cv u := by
  have existsBest : ∃ v, v ∈ S ∧ ∀ z ∈ S, ‖u - v‖ ≤ ‖u - z‖ := ⟨_,best ne cl cv u⟩
  unfold setProj
  rw [dif_pos existsBest]
  exact uniq cv (Classical.choose_spec existsBest) (best ne cl cv u)

theorem solution : Audit.A3619.claim_14 ↔ Audit.A3619s14.claim_1 := by
  constructor
  · intro H m n _ X ne cl cv common a nn r c x₀ _ i
    obtain ⟨z,hz⟩ := common
    let x := projectedSeq X a x₀
    exact H n m X ne cl cv a x (weightedAvg a x) (projectionError X a x) (fun _ _ => rfl)
      (fun k => funext fun j => project (ne j) (cl j) (cv j) (weightedAvg a x k j))
      (fun _ _ => rfl) nn r c z (Set.mem_iInter.mp hz) i
  · intro H n m X ne cl cv a x w e hw hx he nn r c y hy i
    let b := fun k => a (k+1)
    let t := projectedSeq X b (x 1)
    have initial (j) : x 1 j ∈ X j := by
      rw [hx 0]
      exact (best (ne j) (cl j) (cv j) _).1
    have matchX (k) : t k = x (k+1) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [hx (k+1)]
        funext j
        change setProj (X j) (∑ l, b k j l • t k l) = proj n _ _ _ _ _
        rw [ih,← show w (k+1) j = ∑ l, b k j l • x (k+1) l from hw _ _,project (ne j) (cl j) (cv j)]
    have eq : (fun k => e (k+1) i) = fun k => projectionError X b t k i := by
      funext k
      rw [he,← matchX (k+1)]
      change t (k+1) i - w (k+1) i = t (k+1) i - (∑ l, b k i l • t k l)
      conv_rhs => rhs; rw [matchX]
      rw [hw]
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    change Filter.Tendsto (fun k => e (k+1) i) _ _
    rw [eq]
    exact H m n (Nat.pos_of_ne_zero (by have := i.isLt; omega)) X ne cl cv
      ⟨y,Set.mem_iInter.mpr hy⟩ b (fun k => nn (k+1)) (fun k => r (k+1))
      (fun k => c (k+1)) (x 1) initial i

end Sub.S3619s14
