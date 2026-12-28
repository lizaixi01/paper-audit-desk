import Mathlib
import Audit.A3619
import Audit.A3619s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s12

open Audit.A3619 Audit.A3619s12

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

private theorem nearer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (cv : Convex ℝ X) {u v y : E} (h : bestPoint X u v) (hy : y ∈ X) :
    ‖v - y‖ ≤ ‖u - y‖ := by
  have le := (norm_eq_iInf_iff_real_inner_le_zero cv h.1).mp (nearest h) y hy
  have eq : ‖u-y‖ ^ 2 = ‖u-v‖ ^ 2 - 2 * inner ℝ (u-v) (y-v) + ‖y-v‖ ^ 2 := by
    rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]
  rw [norm_sub_rev v y]
  nlinarith [sq_nonneg ‖u-v‖,norm_nonneg (u-y),norm_nonneg (y-v)]

theorem solution : Audit.A3619.claim_12 ↔ Audit.A3619s12.claim_1 := by
  constructor
  · intro H m n _ _ X ne cl cv _ a nn r c t _ hp z hz k
    let x := fun k i => t i k
    let w := fun k i => weightedAverage a t i k
    have out := H n m X ne cl cv (fun k i => a i k) x w (fun k i => x (k+1) i - w k i)
      (fun _ _ => rfl) (fun k => funext fun i => uniq (cv i) (hp i k)
        (best (ne i) (cl i) (cv i) (w k i))) (fun _ _ => rfl) (fun k i => nn i k)
      (fun k i => r i k) c z (Set.mem_iInter.mp hz) k
    exact ⟨out.2,out.1⟩
  · intro H n m X ne cl cv a x w e hw hx _ nn r c z hz k
    by_cases hm : m = 0
    · subst m
      simp
    by_cases hd : n = 0
    · subst n
      simp [Subsingleton.elim (w (k+1)) (w k),Subsingleton.elim (x (k+1)) (x k)]
    have mix (j : ℕ) : (∑ i, ‖w j i - z‖ ^ 2) ≤ (∑ i, ‖x j i - z‖ ^ 2) := by
      let Y : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun _ => Set.univ
      let b := fun i (_ : ℕ) => a j i
      let t : ℕ → Fin m → EuclideanSpace ℝ (Fin n) :=
        Nat.rec (x j) (fun _ v i => ∑ l, a j i l • v l)
      let s := fun i l => t l i
      have mem : z ∈ ⋂ i, Y i := Set.mem_iInter.mpr fun _ => trivial
      have step' (i l) : isProjection (Y i) (weightedAverage b s i l) (s i (l+1)) := by
        refine ⟨trivial,fun q _ => ?_⟩
        change ‖t (l+1) i - t (l+1) i‖ ≤ _
        simp
      have out := H m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hd) Y
        (fun _ => Set.univ_nonempty) (fun _ => isClosed_univ) (fun _ => convex_univ) ⟨z,mem⟩
        b (fun i _ => nn j i) (fun i _ => r j i) (fun _ => c j) s (fun _ => trivial) step' z mem 0
      have eq : w j = t 1 := funext (hw j)
      rw [eq]
      exact out.2
    have projBound : (∑ i, ‖x (k+1) i - z‖ ^ 2) ≤ (∑ i, ‖w k i - z‖ ^ 2) := by
      rw [hx]
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (nearer (cv i)
        (best (ne i) (cl i) (cv i) (w k i)) (hz i)) 2
    exact ⟨projBound.trans (mix k),(mix (k+1)).trans projBound⟩

end Sub.S3619s12
