import Mathlib
import Audit.A3619
import Audit.A3619s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s13

open Audit.A3619 Audit.A3619s13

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

private theorem nearer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (cv : Convex ℝ X) {u v y : E} (h : bestPoint X u v) (hy : y ∈ X) :
    ‖v - y‖ ≤ ‖u - y‖ := by
  have le := (norm_eq_iInf_iff_real_inner_le_zero cv h.1).mp (nearest h) y hy
  have eq : ‖u-y‖ ^ 2 = ‖u-v‖ ^ 2 - 2 * inner ℝ (u-v) (y-v) + ‖y-v‖ ^ 2 := by
    rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]
  rw [norm_sub_rev v y]
  nlinarith [sq_nonneg ‖u-v‖,norm_nonneg (u-y),norm_nonneg (y-v)]

theorem solution : Audit.A3619.claim_13 ↔ Audit.A3619s13.claim_1 := by
  constructor
  · intro H m n _ X a x ne cl cv _ nn r c _ hp z hz
    let w := weightedEstimate a x
    have out := H n m X ne cl cv a x w (fun k i => x (k+1) i - w k i)
      (fun _ _ => rfl) (fun k => funext fun i => uniq (cv i) (hp k i)
        (best (ne i) (cl i) (cv i) (w k i))) (fun _ _ => rfl) nn r c z hz
    exact ⟨antitone_nat_of_succ_le fun k => (out k).2,
      antitone_nat_of_succ_le fun k => (out k).1⟩
  · intro H n m X ne cl cv a x w e hw hx _ nn r c z hz k
    by_cases hm : m = 0
    · subst m
      simp
    have mix (j : ℕ) : (∑ i, ‖w j i - z‖) ≤ (∑ i, ‖x j i - z‖) := by
      let Y : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun _ => Set.univ
      let b := fun (_ : ℕ) => a j
      let t : ℕ → Fin m → EuclideanSpace ℝ (Fin n) :=
        Nat.rec (x j) (fun _ v i => ∑ l, a j i l • v l)
      have mem : z ∈ commonSet Y := fun _ => trivial
      have step' (l i) : IsProjection (Y i) (weightedEstimate b t l i) (t (l+1) i) := by
        refine ⟨trivial,fun q _ => ?_⟩
        change ‖t (l+1) i - t (l+1) i‖ ≤ _
        simp
      have out := H m n (Nat.pos_of_ne_zero hm) Y b t
        (fun _ => Set.univ_nonempty) (fun _ => isClosed_univ) (fun _ => convex_univ) ⟨z,mem⟩
        (fun _ => nn j) (fun _ => r j) (fun _ => c j) (fun _ _ => trivial) step' z mem
      have eq : w j = t 1 := funext (hw j)
      have zero : t 0 = x j := rfl
      have one := out.2 (show 0 ≤ (1:ℕ) by decide)
      dsimp only at one
      rw [zero,← eq] at one
      exact one
    have projBound : (∑ i, ‖x (k+1) i - z‖) ≤ (∑ i, ‖w k i - z‖) := by
      rw [hx]
      apply Finset.sum_le_sum
      intro i _
      exact nearer (cv i) (best (ne i) (cl i) (cv i) (w k i)) (hz i)
    exact ⟨projBound.trans (mix k),(mix (k+1)).trans projBound⟩

end Sub.S3619s13
