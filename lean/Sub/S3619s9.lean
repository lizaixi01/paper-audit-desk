import Mathlib
import Audit.A3619
import Audit.A3619s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s9

open Audit.A3619 Audit.A3619s9

private theorem nearest {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {u v : E} (h : IsProjection X u v) :
    ‖u - v‖ = ⨅ w : X, ‖u - w.val‖ := by
  haveI : Nonempty X := ⟨⟨v,h.1⟩⟩
  apply le_antisymm (le_ciInf (f := fun w : X => ‖u - w.val‖) fun w => h.2 w.val w.property)
  apply ciInf_le (f := fun w : X => ‖u - w.val‖) _ ⟨v,h.1⟩
  exact ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩

private theorem best {n} {S : Set (EuclideanSpace ℝ (Fin n))} (ne : S.Nonempty)
    (cl : IsClosed S) (cv : Convex ℝ S) (u : EuclideanSpace ℝ (Fin n)) :
    IsProjection S u (proj n S ne cl cv u) := by
  obtain ⟨hv,eq⟩ := Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex ne cl.isComplete cv u)
  refine ⟨hv,fun z hz => ?_⟩
  unfold proj
  rw [eq]
  apply ciInf_le (f := fun w : S => ‖u - w.val‖) _ ⟨z,hz⟩
  exact ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩

private theorem uniq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (cv : Convex ℝ X) {u v w : E} (a : IsProjection X u v) (b : IsProjection X u w) :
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

private theorem oneStep (H : Audit.A3619s9.claim_1) {n} (S : Set (EuclideanSpace ℝ (Fin n)))
    (cl : IsClosed S) (cv : Convex ℝ S) (u v y : EuclideanSpace ℝ (Fin n))
    (h : IsProjection S u v) (hy : y ∈ S) :
    ‖v - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 - ‖v - u‖ ^ 2 := by
  let Y (i : Fin 2) := if i = 0 then S else Set.univ
  let a (i j : Fin 2) (k : ℕ) : ℝ := if k = 0 then (if i = j then 0 else 1)
    else (if i = j then 1 else 0)
  let x (i : Fin 2) (k : ℕ) := if k = 0 then (if i = 0 then y else u)
    else (if i = 0 then v else y)
  let w (i : Fin 2) (k : ℕ) := if i = 0 then (if k = 0 then u else v) else y
  have mem (i) : y ∈ Y i := by fin_cases i <;> simp [Y,hy]
  have ds : DoublyStochastic a := by
    refine ⟨?_,?_,?_⟩
    · intro i j k
      unfold a
      split_ifs <;> norm_num
    all_goals intro i k; fin_cases i <;> cases k <;> simp [a,Fin.sum_univ_two]
  have hw (i k) : w i k = ∑ j, a i j k • x j k := by
    fin_cases i <;> cases k <;> simp [a,x,w,Fin.sum_univ_two]
  have ini (i) : x i 0 ∈ Y i := by fin_cases i <;> simp [x,Y,hy]
  have hp (i k) : IsProjection (Y i) (w i k) (x i (k+1)) := by
    fin_cases i
    · cases k
      · exact h
      · exact
          (show IsProjection S v v from ⟨h.1,fun z _ => by simp⟩)
    · exact
        (show IsProjection Set.univ y y from ⟨trivial,fun z _ => by simp⟩)
  exact H n 2 (by decide) Y
    (by intro i;fin_cases i <;> simp [Y,cv,convex_univ])
    (by intro i;fin_cases i <;> simp [Y,cl,isClosed_univ])
    ⟨y,mem⟩ a ds x ini w hw hp (fun i k => x i (k+1) - w i k)
    (fun _ _ => rfl) 0 y mem 0

theorem solution : Audit.A3619.claim_9 ↔ Audit.A3619s9.claim_1 := by
  constructor
  · intro H n m _ X cv cl common a ds x _ w hw hp e he k y hy i
    let ne := fun j => (show (X j).Nonempty from ⟨y,hy j⟩)
    exact H n m X ne cl cv (fun r j l => a j l r) (fun r j => x j r)
      (fun r j => w j r) (fun r j => e j r) (fun r j => hw j r)
      (fun r => funext fun j => uniq (cv j) (hp j r) (best (ne j) (cl j) (cv j) _))
      (fun r j => he j r) (fun r j l => ds.1 j l r)
      (fun r j => ds.2.1 j r) (fun r j => ds.2.2 j r) y hy k i
  · intro H n m X ne cl cv a x w e _ stepX err _ _ _ y hy k i
    rw [err,stepX]
    exact oneStep H (X i) (cl i) (cv i) (w k i) _ y
      (best (ne i) (cl i) (cv i) _) (hy i)

end Sub.S3619s9
