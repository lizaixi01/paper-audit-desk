import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11451

open MeasureTheory Finset

variable {p : ℕ}

noncomputable def knockFlip (i : Fin p) (w : Fin p → ℝ) : Fin p → ℝ :=
  fun j => if j = i then -w j else w j

noncomputable def knockPos (w : Fin p → ℝ) (t : ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun j => t ≤ w j)

noncomputable def knockNeg (w : Fin p → ℝ) (t : ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun j => w j ≤ -t)

noncomputable def knockRatio (w : Fin p → ℝ) (t : ℝ) : ℝ :=
  (1 + ((knockNeg w t).card : ℝ)) / max ((knockPos w t).card : ℝ) 1

noncomputable def knockPassing (q : ℝ) (w : Fin p → ℝ) : Finset ℝ :=
  (Finset.univ.image (fun j => |w j|)).filter (fun t => 0 < t ∧ knockRatio w t ≤ q)

-- Definition 2. With no feasible threshold, +∞ selects no real statistic.
noncomputable def knockSelect (q : ℝ) (w : Fin p → ℝ) : Finset (Fin p) :=
  if h : (knockPassing q w).Nonempty then knockPos w ((knockPassing q w).min' h) else ∅

noncomputable def knockDen (q : ℝ) (w : Fin p → ℝ) : ℝ :=
  max ((knockSelect q w).card : ℝ) 1

noncomputable def knockFDP (H : Finset (Fin p)) (q : ℝ) (w : Fin p → ℝ) : ℝ :=
  ((H.filter (fun i => i ∈ knockSelect q w)).card : ℝ) / knockDen q w

noncomputable def knockShare (q : ℝ) (i : Fin p) (w : Fin p → ℝ) : ℝ :=
  if i ∈ knockSelect q w then 1 / knockDen q w else 0

theorem knock_den_pos (q : ℝ) (w : Fin p → ℝ) : 0 < knockDen q w :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

theorem knock_select_iff (q : ℝ) (w : Fin p → ℝ) (i : Fin p) :
    i ∈ knockSelect q w ↔ ∃ j : Fin p,
      0 < |w j| ∧ knockRatio w |w j| ≤ q ∧ |w j| ≤ w i := by
  have mem (t : ℝ) : t ∈ knockPassing q w ↔
      (∃ j, |w j| = t) ∧ 0 < t ∧ knockRatio w t ≤ q := by
    simp [knockPassing]
  constructor
  · intro hi
    unfold knockSelect at hi
    split at hi
    · rename_i h
      obtain ⟨⟨j, hj⟩, ht, hq⟩ := (mem _).mp (Finset.min'_mem (knockPassing q w) h)
      refine ⟨j, ?_⟩
      rw [hj]
      exact ⟨ht, hq, (Finset.mem_filter.mp hi).2⟩
    · exact (Finset.notMem_empty _ hi).elim
  · rintro ⟨j, ht, hq, hji⟩
    have hj : |w j| ∈ knockPassing q w := (mem _).mpr ⟨⟨j, rfl⟩, ht, hq⟩
    have h : (knockPassing q w).Nonempty := ⟨_, hj⟩
    rw [knockSelect, dite_eq_left h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.min'_le _ _ hj).trans hji⟩

theorem knock_flip_abs (w : Fin p → ℝ) (i j : Fin p) : |knockFlip i w j| = |w j| := by
  by_cases h : j = i <;> simp [knockFlip, h]

theorem knock_flip_counts (w : Fin p → ℝ) (i : Fin p) {t : ℝ}
    (ht : 0 < t) (hi : w i ≤ -t) :
    (knockPos (knockFlip i w) t).card = (knockPos w t).card + 1 ∧
    (knockNeg (knockFlip i w) t).card + 1 = (knockNeg w t).card := by
  have hip : t ≤ -w i := by linarith
  have hin : ¬ t ≤ w i := by linarith
  have him : ¬ -w i ≤ -t := by linarith
  have hp : knockPos (knockFlip i w) t = insert i (knockPos w t) := by
    ext j
    simp only [knockPos, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst j
      simp [knockFlip, hip]
    · simp [knockFlip, hj]
  have hn : insert i (knockNeg (knockFlip i w) t) = knockNeg w t := by
    ext j
    simp only [knockNeg, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [knockFlip, hj]
  constructor
  · rw [hp, Finset.card_insert_of_notMem]
    simp [knockPos, hin]
  · rw [← hn, Finset.card_insert_of_notMem]
    rw [knockNeg, Finset.mem_filter]
    simp [knockFlip, him]


theorem knock_flip_ratio (w : Fin p → ℝ) (i : Fin p) {t : ℝ}
    (ht : 0 < t) (hi : w i ≤ -t) :
    knockRatio (knockFlip i w) t =
      ((knockNeg w t).card : ℝ) / max (((knockPos w t).card + 1 : ℕ) : ℝ) 1 := by
  obtain ⟨hp, hn⟩ := knock_flip_counts w i ht hi
  simp only [knockRatio, hp, ← hn, Nat.cast_add, Nat.cast_one, add_comm]

-- Choose the largest w k in A. A threshold selecting k after its flip is
-- below every -w i for i in A, so all those flips have the same counts there.
theorem knock_common_bound (q : ℝ) (hq : 0 ≤ q) (w : Fin p → ℝ) (A : Finset (Fin p))
    (hs : ∀ i ∈ A, i ∈ knockSelect q (knockFlip i w)) :
    ∀ i ∈ A, (A.card : ℝ) ≤ q * knockDen q (knockFlip i w) := by
  intro i hi
  obtain ⟨k, hk, hmax⟩ := A.exists_max_image w ⟨i, hi⟩
  obtain ⟨j, ht, hpass, hkj⟩ := (knock_select_iff _ _ _).mp (hs k hk)
  rw [knock_flip_abs] at ht hpass hkj
  have hkk : knockFlip k w k = -w k := by simp [knockFlip]
  rw [hkk] at hkj
  have hneg : ∀ a ∈ A, w a ≤ -|w j| := by
    intro a ha
    exact (hmax a ha).trans (by linarith)
  have hsub : A ⊆ knockNeg w |w j| :=
    fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg a ha⟩
  rw [knock_flip_ratio w k ht (hneg k hk)] at hpass
  have hpos : knockPos (knockFlip i w) |w j| ⊆ knockSelect q (knockFlip i w) := by
    intro a ha
    refine (knock_select_iff _ _ _).mpr ⟨j, ?_⟩
    rw [knock_flip_abs, knock_flip_ratio w i ht (hneg i hi)]
    exact ⟨ht, hpass, (Finset.mem_filter.mp ha).2⟩
  have hcount := Finset.card_le_card hpos
  rw [(knock_flip_counts w i ht (hneg i hi)).1] at hcount
  calc
    (A.card : ℝ) ≤ ((knockNeg w |w j|).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ q * max (((knockPos w |w j|).card + 1 : ℕ) : ℝ) 1 :=
      (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mp hpass
    _ ≤ q * knockDen q (knockFlip i w) :=
      mul_le_mul_of_nonneg_left (max_le_max (Nat.cast_le.mpr hcount) le_rfl) hq

theorem knock_flip_sum (H : Finset (Fin p)) (q : ℝ) (hq : 0 ≤ q) (w : Fin p → ℝ) :
    (∑ i ∈ H, knockShare q i (knockFlip i w)) ≤ q := by
  let A := H.filter (fun i => i ∈ knockSelect q (knockFlip i w))
  have hs : ∀ i ∈ A, i ∈ knockSelect q (knockFlip i w) :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have heq : (∑ i ∈ H, knockShare q i (knockFlip i w)) =
      ∑ i ∈ A, 1 / knockDen q (knockFlip i w) := by
    unfold A
    simp only [Finset.sum_filter, knockShare]
  rw [heq]
  by_cases ha : A.Nonempty
  · have hcard : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
    calc
      (∑ i ∈ A, 1 / knockDen q (knockFlip i w)) ≤ ∑ _i ∈ A, q / (A.card : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [div_le_div_iff₀ (knock_den_pos _ _) hcard, one_mul]
        exact knock_common_bound q hq w A hs i hi
      _ = q := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.sum_empty]
    exact hq

theorem knock_fdp_sum (H : Finset (Fin p)) (q : ℝ) (w : Fin p → ℝ) :
    knockFDP H q w = ∑ i ∈ H, knockShare q i w := by
  rw [knockFDP, Finset.natCast_card_filter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ knockSelect q w <;> simp [knockShare, hi]

theorem knock_flip_meas (i : Fin p) : Measurable (knockFlip i) := by
  apply Measurable.of_eval
  intro j
  by_cases he : j = i
  · simp only [knockFlip, he, ↓reduceIte]
    exact (measurable_pi_apply i).neg
  · simp only [knockFlip, he, ↓reduceIte]
    exact measurable_pi_apply j

theorem knock_ratio_meas (j : Fin p) :
    Measurable (fun w : Fin p → ℝ => knockRatio w |w j|) := by
  have ht : Measurable (fun w : Fin p → ℝ => |w j|) :=
    (continuous_apply j).abs.measurable
  have hp : Measurable (fun w : Fin p → ℝ => ((knockPos w |w j|).card : ℝ)) := by
    simp only [knockPos, Finset.natCast_card_filter]
    exact Finset.measurable_fun_sum _ fun k _ =>
      Measurable.ite (measurableSet_le ht (measurable_pi_apply k)) measurable_const measurable_const
  have hn : Measurable (fun w : Fin p → ℝ => ((knockNeg w |w j|).card : ℝ)) := by
    simp only [knockNeg, Finset.natCast_card_filter]
    exact Finset.measurable_fun_sum _ fun k _ =>
      Measurable.ite (measurableSet_le (measurable_pi_apply k) ht.neg) measurable_const measurable_const
  exact (measurable_const.add hn).div (hp.max measurable_const)

theorem knock_select_meas (q : ℝ) (i : Fin p) :
    MeasurableSet {w : Fin p → ℝ | i ∈ knockSelect q w} := by
  simp only [knock_select_iff, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have ht : Measurable (fun w : Fin p → ℝ => |w j|) :=
    (continuous_apply j).abs.measurable
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) ht).inter
    ((measurableSet_le (knock_ratio_meas j) (measurable_const (a := q))).inter
      (measurableSet_le ht (measurable_pi_apply i)))

theorem knock_share_meas (q : ℝ) (i : Fin p) : Measurable (knockShare q i) := by
  have hcard : Measurable (fun w : Fin p → ℝ => ((knockSelect q w).card : ℝ)) := by
    have hsum (w : Fin p → ℝ) : ((knockSelect q w).card : ℝ) =
        ∑ k : Fin p, if k ∈ knockSelect q w then (1 : ℝ) else 0 := by
      simp
    simp_rw [hsum]
    exact Finset.measurable_fun_sum _ fun k _ =>
      Measurable.ite (knock_select_meas q k) measurable_const measurable_const
  have hd : Measurable (knockDen (p := p) q) :=
    hcard.max (measurable_const (a := (1 : ℝ)))
  exact Measurable.ite (knock_select_meas q i)
    ((measurable_const (a := (1 : ℝ))).div hd) measurable_const

theorem knock_share_integrable {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → Fin p → ℝ)
    (hm : Measurable W) (q : ℝ) (i : Fin p) :
    Integrable (fun x => knockShare q i (W x)) P := by
  refine Integrable.of_bound ((knock_share_meas q i).comp hm).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖knockShare q i (W x)‖ ≤ 1
  unfold knockShare
  split
  · have hd := knock_den_pos q (W x)
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd), div_le_iff₀ hd, one_mul]
    exact le_max_right _ _
  · simp

theorem knock_fdr :
  ∀ (p : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → Fin p → ℝ) (H : Finset (Fin p)) (q : ℝ),
    Measurable W → 0 ≤ q → q ≤ 1 →
    (∀ i ∈ H, P.map (knockFlip i ∘ W) = P.map W) →
    (∫ x, knockFDP H q (W x) ∂P) ≤ q := by
  intro p Ω m P ip W H q hm hq _ hs
  have hm' (i : Fin p) : Measurable (knockFlip i ∘ W) := (knock_flip_meas i).comp hm
  let f := fun (i : Fin p) (x : Ω) => knockShare q i (W x)
  let g := fun (i : Fin p) (x : Ω) => knockShare q i (knockFlip i (W x))
  have hf : ∀ i ∈ H, Integrable (f i) P :=
    fun i _ => knock_share_integrable P W hm q i
  have hg : ∀ i ∈ H, Integrable (g i) P :=
    fun i _ => knock_share_integrable P _ (hm' i) q i
  have heq (i : Fin p) (hi : i ∈ H) : (∫ x, f i x ∂P) = ∫ x, g i x ∂P := by
    calc
      (∫ x, f i x ∂P) = ∫ w, knockShare q i w ∂P.map W :=
        (integral_map hm.aemeasurable (knock_share_meas q i).aestronglyMeasurable).symm
      _ = ∫ w, knockShare q i w ∂P.map (knockFlip i ∘ W) := by rw [hs i hi]
      _ = ∫ x, g i x ∂P :=
        integral_map (hm' i).aemeasurable (knock_share_meas q i).aestronglyMeasurable
  calc
    (∫ x, knockFDP H q (W x) ∂P) = ∫ x, ∑ i ∈ H, f i x ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => knock_fdp_sum H q (W x))
    _ = ∑ i ∈ H, ∫ x, f i x ∂P := integral_finsetSum H hf
    _ = ∑ i ∈ H, ∫ x, g i x ∂P := Finset.sum_congr rfl heq
    _ = ∫ x, ∑ i ∈ H, g i x ∂P := (integral_finsetSum H hg).symm
    _ ≤ ∫ _x, q ∂P :=
      integral_mono (integrable_finsetSum H hg) (integrable_const q) fun x =>
        knock_flip_sum H q hq (W x)
    _ = q := by simp



open ProbabilityTheory
open scoped RealInnerProductSpace

variable {n : ℕ}

abbrev knockStat (n p : ℕ) :=
  (Fin p → EuclideanSpace ℝ (Fin n)) → (Fin p → EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin n) → Fin p → ℝ

-- Model (1.1). The expectation uses z distributed according to stdGaussian.
noncomputable def knockY (X : Fin p → EuclideanSpace ℝ (Fin n)) (β : Fin p → ℝ)
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (∑ j, β j • X j) + σ • z

theorem knockY_meas (X : Fin p → EuclideanSpace ℝ (Fin n)) (β : Fin p → ℝ) (σ : ℝ) :
    Measurable (knockY X β σ) := by
  unfold knockY
  fun_prop

def knockGram (X X' : Fin p → EuclideanSpace ℝ (Fin n)) (s : Fin p → ℝ) : Prop :=
  (∀ j, 0 ≤ s j) ∧
  (∀ j k, ⟪X' j, X' k⟫ = ⟪X j, X k⟫) ∧
  (∀ j k, ⟪X j, X' k⟫ = ⟪X j, X k⟫ - (if j = k then s j else 0))

-- Definition 3. The missing fourth Gram block is the transpose of the mixed block.
def knockSuff (F : knockStat n p) : Prop :=
  ∀ (X X' U U' : Fin p → EuclideanSpace ℝ (Fin n)) (y v : EuclideanSpace ℝ (Fin n)),
    (∀ j k, ⟪X j, X k⟫ = ⟪U j, U k⟫) →
    (∀ j k, ⟪X j, X' k⟫ = ⟪U j, U' k⟫) →
    (∀ j k, ⟪X' j, X' k⟫ = ⟪U' j, U' k⟫) →
    (∀ j, ⟪X j, y⟫ = ⟪U j, v⟫) →
    (∀ j, ⟪X' j, y⟫ = ⟪U' j, v⟫) → F X X' y = F U U' v

-- Definition 4. Swap each indicated pair of columns.
def knockAnti (F : knockStat n p) (X X' : Fin p → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (S : Finset (Fin p)) (y : EuclideanSpace ℝ (Fin n)),
    F (fun j => if j ∈ S then X' j else X j) (fun j => if j ∈ S then X j else X' j) y =
      fun j => if j ∈ S then -F X X' y j else F X X' y j

theorem knock_reflect (X X' : Fin p → EuclideanSpace ℝ (Fin n)) (s : Fin p → ℝ)
    (hg : knockGram X X' s) (i : Fin p) :
    ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Function.Involutive R ∧
      (∀ j, R (X j) = if j = i then X' j else X j) ∧
      (∀ j, R (X' j) = if j = i then X j else X' j) := by
  let K := (Submodule.span ℝ ({X i - X' i} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  have hn : ‖X i‖ = ‖X' i‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hg.2.1]
  have hswap : K.reflection (X i) = X' i := Submodule.reflection_sub hn
  refine ⟨K.reflection, K.reflection_involutive, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · rw [ite_eq_left h, h]
      exact hswap
    rw [ite_eq_right h]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
      hg.2.2, ite_eq_right h, sub_zero, sub_self]
  · intro j
    by_cases h : j = i
    · rw [ite_eq_left h, h]
      exact (congrArg K.reflection hswap.symm).trans (K.reflection_reflection _)
    rw [ite_eq_right h]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
      hg.2.1, hg.2.2, ite_eq_right (Ne.symm h), sub_zero, sub_self]

theorem knock_flip_law (X X' : Fin p → EuclideanSpace ℝ (Fin n)) (β : Fin p → ℝ)
    (σ : ℝ) (s : Fin p → ℝ) (F : knockStat n p)
    (hg : knockGram X X' s) (hs : knockSuff F) (ha : knockAnti F X X')
    (hm : Measurable (F X X')) (i : Fin p) (hi : β i = 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (knockFlip i ∘ (F X X' ∘ knockY X β σ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (F X X' ∘ knockY X β σ) := by
  obtain ⟨R, hR, hx, hx'⟩ := knock_reflect X X' s hg i
  have hμ : R (∑ j, β j • X j) = ∑ j, β j • X j := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hx]
    by_cases h : j = i
    · simp [h, hi]
    rw [ite_eq_right h]
  have hy (z : EuclideanSpace ℝ (Fin n)) : R (knockY X β σ z) = knockY X β σ (R z) := by
    rw [knockY, map_add, hμ, map_smul, knockY]
  have hflip : knockFlip i ∘ (F X X' ∘ knockY X β σ) = (F X X' ∘ knockY X β σ) ∘ R := by
    funext z
    simp only [Function.comp_apply, ← hy]
    let y := knockY X β σ z
    have hresp (v : EuclideanSpace ℝ (Fin n)) : ⟪R v, y⟫ = ⟪v, R y⟫ := by
      rw [← R.inner_map_map v (R y), hR y]
    calc
      knockFlip i (F X X' y) = F (fun j => R (X j)) (fun j => R (X' j)) y := by
        unfold knockFlip
        simpa only [hx, hx', Finset.mem_singleton] using (ha {i} y).symm
      _ = F X X' (R y) := hs _ _ _ _ _ _
        (fun j k => R.inner_map_map (X j) (X k))
        (fun j k => R.inner_map_map (X j) (X' k))
        (fun j k => R.inner_map_map (X' j) (X' k))
        (fun j => hresp (X j)) (fun j => hresp (X' j))
  rw [hflip, ← Measure.map_map (hm.comp (knockY_meas X β σ)) R.continuous.measurable,
    stdGaussian_map]

-- The fixed-pair proof needs only (1.3), with no rank, normalization or
-- dimension requirements. Any real scale gives noise of variance σ².
theorem knock_fixed_fdr :
  ∀ (n p : ℕ) (X X' : Fin p → EuclideanSpace ℝ (Fin n))
    (β : Fin p → ℝ) (σ : ℝ) (s : Fin p → ℝ) (F : knockStat n p) (q : ℝ),
    knockGram X X' s → knockSuff F → knockAnti F X X' → Measurable (F X X') →
    0 ≤ q → q ≤ 1 →
    (∫ z, knockFDP (Finset.univ.filter (fun j => β j = 0)) q
      (F X X' (knockY X β σ z)) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤ q := by
  intro n p X X' β σ s F q hgram hsuff hanti hm hq hq1
  refine knock_fdr p (EuclideanSpace ℝ (Fin n)) (stdGaussian _)
    (F X X' ∘ knockY X β σ) (Finset.univ.filter (fun j => β j = 0)) q
    (hm.comp (knockY_meas X β σ)) hq hq1 ?_
  intro i hi
  exact knock_flip_law X X' β σ s F hgram hsuff hanti hm i (Finset.mem_filter.mp hi).2

-- Step 1, L319–332. The original Gram matrix is Σ = XᵀX.
noncomputable def knockSigma (X : Fin p → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin p) (Fin p) ℝ := Matrix.of fun j k => ⟪X j, X k⟫

noncomputable def knockCols (U : Fin p → EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) : EuclideanSpace ℝ (Fin n) :=
  ∑ t, C t j • U t

-- Equations (1.4) and (2.2), L360–380 and L724–747. The inner products
-- specify UᵀU = I and XᵀU = 0. The factor equation specifies CᵀC entrywise.
def knockConstruction (X X' : Fin p → EuclideanSpace ℝ (Fin n)) (s : Fin p → ℝ) : Prop :=
  (∀ j, 0 ≤ s j) ∧
  (2 • knockSigma X - Matrix.diagonal s).PosSemidef ∧
  ∃ (U : Fin p → EuclideanSpace ℝ (Fin n)) (C : Matrix (Fin p) (Fin p) ℝ),
    (∀ j k, ⟪U j, U k⟫ = if j = k then 1 else 0) ∧
    (∀ j k, ⟪X j, U k⟫ = 0) ∧
    (∀ j k, ∑ t, C t j * C t k =
      (if j = k then 2 * s j else 0) - s j * (knockSigma X)⁻¹ j k * s k) ∧
    (∀ j, X' j = X j - s j • knockCols X (knockSigma X)⁻¹ j + knockCols U C j)

theorem knock_dual_inner (X : Fin p → EuclideanSpace ℝ (Fin n))
    (hi : IsUnit (knockSigma X).det) (j k : Fin p) :
    ⟪X j, knockCols X (knockSigma X)⁻¹ k⟫ = if j = k then 1 else 0 := by
  calc
    _ = (knockSigma X * (knockSigma X)⁻¹) j k := by
      rw [knockCols, inner_sum, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      rw [real_inner_smul_right]
      exact mul_comm _ _
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hi, Matrix.one_apply]

-- Derive (1.3) from the construction. No exchangeability or Gram law
-- for X' is included in the construction hypotheses.
theorem knock_construction_gram (X X' : Fin p → EuclideanSpace ℝ (Fin n))
    (s : Fin p → ℝ) (hi : IsUnit (knockSigma X).det) (hc : knockConstruction X X' s) :
    knockGram X X' s := by
  obtain ⟨hs, _, U, C, hu, hxu, hfac, hx⟩ := hc
  let A := knockCols X (knockSigma X)⁻¹
  let B := knockCols U C
  have hxa (j k : Fin p) : ⟪X j, A k⟫ = if j = k then 1 else 0 :=
    knock_dual_inner X hi j k
  have hax (j k : Fin p) : ⟪A j, X k⟫ = if k = j then 1 else 0 :=
    (real_inner_comm _ _).trans (hxa k j)
  have haa (j k : Fin p) : ⟪A j, A k⟫ = (knockSigma X)⁻¹ j k := by
    change ⟪A j, ∑ t, (knockSigma X)⁻¹ t k • X t⟫ = _
    simp [inner_sum, real_inner_smul_right, hax]
  have hxb (j k : Fin p) : ⟪X j, B k⟫ = 0 := by
    simp [B, knockCols, inner_sum, real_inner_smul_right, hxu]
  have hbx (j k : Fin p) : ⟪B j, X k⟫ = 0 := (real_inner_comm _ _).trans (hxb k j)
  have hab (j k : Fin p) : ⟪A j, B k⟫ = 0 := by
    change ⟪∑ t, (knockSigma X)⁻¹ t j • X t, B k⟫ = _
    simp [sum_inner, real_inner_smul_left, hxb]
  have hba (j k : Fin p) : ⟪B j, A k⟫ = 0 := (real_inner_comm _ _).trans (hab k j)
  have hub (j k : Fin p) : ⟪U j, B k⟫ = C j k := by
    simp [B, knockCols, inner_sum, real_inner_smul_right, hu]
  have hbb (j k : Fin p) : ⟪B j, B k⟫ =
      (if j = k then 2 * s j else 0) - s j * (knockSigma X)⁻¹ j k * s k := by
    change ⟪∑ t, C t j • U t, B k⟫ = _
    simp only [sum_inner, real_inner_smul_left, hub]
    exact hfac j k
  have hx' (j : Fin p) : X' j = X j - s j • A j + B j := hx j
  refine ⟨hs, ?_, ?_⟩
  · intro j k
    rw [hx' j, hx' k]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hxa, hax, haa, hxb, hbx, hab, hba, hbb]
    by_cases h : j = k
    · subst k
      simp only [↓reduceIte]
      ring
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
      ring
  · intro j k
    rw [hx' k, inner_add_right, inner_sub_right, real_inner_smul_right, hxa, hxb]
    by_cases h : j = k <;> simp [h]

-- Section 2.1.2, L802–838. Index the 2p rows as n original rows and
-- 2p - n extra rows, with zeros in the extended design.
noncomputable def knockPad (X : Fin p → EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    EuclideanSpace ℝ (Fin (n + (2 * p - n))) :=
  WithLp.toLp 2 (Fin.append (fun i => X j i) (fun _ : Fin (2 * p - n) => (0 : ℝ)))

theorem knock_pad_sigma (X : Fin p → EuclideanSpace ℝ (Fin n)) :
    knockSigma (knockPad X) = knockSigma X := by
  ext j k
  simp only [knockSigma, Matrix.of_apply, knockPad, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Pi.star_apply]
  rw [Fin.sum_univ_add]
  simp

-- Known scale: a single standard Gaussian on all 2p rows gives independent
-- original and appended noises. No plug-in estimate of σ is used.
theorem knock_augmented_fdr (X : Fin p → EuclideanSpace ℝ (Fin n))
    (X' : Fin p → EuclideanSpace ℝ (Fin (n + (2 * p - n))))
    (β : Fin p → ℝ) (σ : ℝ) (s : Fin p → ℝ)
    (F : knockStat (n + (2 * p - n)) p) (q : ℝ) :
    p < n → n < 2 * p → IsUnit (knockSigma X).det → (∀ j, knockSigma X j j = 1) →
    0 ≤ σ → knockConstruction (knockPad X) X' s → knockSuff F → knockAnti F (knockPad X) X' →
    Measurable (F (knockPad X) X') → 0 ≤ q → q ≤ 1 →
    (∫ z, knockFDP (Finset.univ.filter (fun j => β j = 0)) q
      (F (knockPad X) X' (knockY (knockPad X) β σ z))
        ∂stdGaussian (EuclideanSpace ℝ (Fin (n + (2 * p - n))))) ≤ q := by
  intro _ _ hi _ _ hc
  have hi' : IsUnit (knockSigma (knockPad X)).det := by rw [knock_pad_sigma]; exact hi
  exact knock_fixed_fdr _ _ _ _ β σ s F q (knock_construction_gram _ _ _ hi' hc)

-- Theorem 2, L578–589. Step 1, L301–305,319–323,360–380 and Definition 1,
-- L518–521, prescribe the original design and the natural construction.
-- Equation (2.2), L740–747, specifies C by CᵀC, including every Cholesky choice.
-- The stronger knock_fixed_fdr above covers any pair satisfying (1.3) in
-- every dimension, even if Σ is singular. For p < n < 2p, knock_augmented_fdr
-- uses the exact Gaussian model on 2p rows. Estimated scale in L814–834 is approximate.
-- [REPAIR] IMPLICIT_GUARD: L582-588,855-865. A statistic is measurable in the response at these fixed designs, so its law and the FDP expectation are defined.
def claim_1 : Prop :=
  ∀ (n p : ℕ) (X X' : Fin p → EuclideanSpace ℝ (Fin n))
    (β : Fin p → ℝ) (σ : ℝ) (s : Fin p → ℝ) (F : knockStat n p) (q : ℝ),
    p < n → 2 * p ≤ n → IsUnit (knockSigma X).det → (∀ j, knockSigma X j j = 1) →
    0 ≤ σ → knockConstruction X X' s → knockSuff F → knockAnti F X X' →
    Measurable (F X X') → 0 ≤ q → q ≤ 1 →
    (∫ z, knockFDP (Finset.univ.filter (fun j => β j = 0)) q
      (F X X' (knockY X β σ z)) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤ q

theorem prove_claim_1 : claim_1 := by
  intro n p X X' β σ s F q _ _ hi _ _ hc
  exact knock_fixed_fdr n p X X' β σ s F q (knock_construction_gram X X' s hi hc)

end Audit.A11451
