import Mathlib
import Audit.A3619
import Audit.A3619s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s21

open Audit.A3619 Audit.A3619s21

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

private theorem project {n} {S : Set (EuclideanSpace ℝ (Fin n))}
    (ne : S.Nonempty) (cl : IsClosed S) (cv : Convex ℝ S) (u : EuclideanSpace ℝ (Fin n)) :
    euclidProjection n S u = proj n S ne cl cv u := by
  have existsBest : ∃ v, v ∈ S ∧ ∀ z ∈ S, ‖u - v‖ ≤ ‖u - z‖ := ⟨_,best ne cl cv u⟩
  unfold euclidProjection
  rw [dif_pos existsBest]
  exact uniq cv (Classical.choose_spec existsBest) (best ne cl cv u)

theorem solution : Audit.A3619.claim_21 ↔ Audit.A3619s21.claim_1 := by
  constructor
  · rintro H n m _ X ne cl cv _ f cf a ⟨η,p,t,l,u⟩ nn r c α ha x ini d sub hx z hz k
    let v := fun k i => weightedAverage n m a x i k
    let b := fun k i => v k i - α k • d i k
    let e := fun k i => projectionError n (X i) (b k i)
    exact H n m X ne cl cv f (fun k i => a i k) α (fun k i => x i k) v
      (fun k i => d i k) e cf ⟨η,p,t,fun k i => l i k,fun k i => u i k⟩
      (fun k i => nn i k) (fun k i => r i k) (fun k j => c j k) ha ini (fun _ _ => rfl)
      (fun k i => sub i k) (fun k i => (hx i k).trans (project (ne i) (cl i) (cv i) _))
      (by intro k i;rw [hx];rfl) z (Set.mem_iInter.mpr hz) k
  · rintro H n m X ne cl cv f a α x v d e cf ⟨η,p,t,l,u⟩ nn r c ha ini hv sub hx he z hz k
    by_cases hm : m = 0
    · subst m
      simp
    let b := fun i k => a k i
    let s := fun i k => x k i
    have avgEq (i k) : weightedAverage n m b s i k = v k i := (hv k i).symm
    have zmem : z ∈ commonSet n m X := Set.mem_iInter.mp hz
    have px (i k) : x (k+1) i = euclidProjection n (X i) (v k i - α k • d k i) :=
      (hx k i).trans (project (ne i) (cl i) (cv i) _).symm
    have err (i k) : projectionError n (X i) (v k i - α k • d k i) = e k i := by
      rw [he,px]
      rfl
    have out := H n m (Nat.pos_of_ne_zero hm) X ne cl cv ⟨z,zmem⟩ f cf b
      ⟨η,p,t,fun i k => l k i,fun i k => u k i⟩ (fun i k => nn k i)
      (fun i k => r k i) (fun j k => c k j) α ha s ini (fun i k => d k i)
      (by intro i k; rw [avgEq]; exact sub k i)
      (by intro i k; rw [avgEq]; exact px i k) z zmem k
    simp only [avgEq,err] at out
    exact out

end Sub.S3619s21
