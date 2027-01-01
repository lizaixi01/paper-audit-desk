import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11452

-- Reworked from our earlier fixed-design proof, Round53/Knock/Complete.lean
-- lines 14-259, with a common argument for both rules and all finite measures.
-- No fixed-design or Gaussian hypothesis is used here.
open MeasureTheory Finset
open scoped ENNReal

variable {p : ℕ}

noncomputable def knockFlip (i : Fin p) (w : Fin p → ℝ) : Fin p → ℝ :=
  fun j => if j = i then -w j else w j

noncomputable def knockPos (w : Fin p → ℝ) (t : ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun j => t ≤ w j)

noncomputable def knockNeg (w : Fin p → ℝ) (t : ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun j => w j ≤ -t)

-- b = false gives Knockoffs, b = true gives Knockoffs+.
-- [REPAIR] IMPLICIT_GUARD: L1710-1732. At a positive observed magnitude a zero upper-tail count forces a nonzero lower-tail count. Cross multiplication rejects this infinite ratio.
noncomputable def knockGap (b : Bool) (q : ℝ) (w : Fin p → ℝ) (t : ℝ) : ℝ :=
  (if b then 1 else 0) + ((knockNeg w t).card : ℝ) - q * ((knockPos w t).card : ℝ)

noncomputable def knockPassing (b : Bool) (q : ℝ) (w : Fin p → ℝ) : Finset ℝ :=
  (Finset.univ.image (fun j => |w j|)).filter (fun t => 0 < t ∧ knockGap b q w t ≤ 0)

-- L1718. With no feasible threshold, +∞ selects no real statistic.
noncomputable def knockSelect (b : Bool) (q : ℝ) (w : Fin p → ℝ) : Finset (Fin p) :=
  if h : (knockPassing b q w).Nonempty then knockPos w ((knockPassing b q w).min' h) else ∅

noncomputable def knockDen (b : Bool) (q : ℝ) (w : Fin p → ℝ) : ℝ :=
  if b then max ((knockSelect b q w).card : ℝ) 1 else ((knockSelect b q w).card : ℝ) + 1 / q

noncomputable def knockFDP (b : Bool) (H : Finset (Fin p)) (q : ℝ) (w : Fin p → ℝ) : ℝ :=
  ((H.filter (fun i => i ∈ knockSelect b q w)).card : ℝ) / knockDen b q w

noncomputable def knockShare (b : Bool) (q : ℝ) (i : Fin p) (w : Fin p → ℝ) : ℝ :=
  if i ∈ knockSelect b q w then 1 / knockDen b q w else 0

theorem knock_den_bound (b : Bool) (q : ℝ) (w : Fin p → ℝ) :
    min 1 (1 / q) ≤ knockDen b q w := by
  unfold knockDen
  split
  · exact (min_le_left _ _).trans (le_max_right _ _)
  · exact (min_le_right _ _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem knock_den_pos (b : Bool) (q : ℝ) (hq : 0 < q) (w : Fin p → ℝ) : 0 < knockDen b q w :=
  lt_of_lt_of_le (lt_min zero_lt_one (one_div_pos.mpr hq)) (knock_den_bound b q w)

theorem knock_select_iff (b : Bool) (q : ℝ) (w : Fin p → ℝ) (i : Fin p) :
    i ∈ knockSelect b q w ↔ ∃ j : Fin p,
      0 < |w j| ∧ knockGap b q w |w j| ≤ 0 ∧ |w j| ≤ w i := by
  have mem (t : ℝ) : t ∈ knockPassing b q w ↔
      (∃ j, |w j| = t) ∧ 0 < t ∧ knockGap b q w t ≤ 0 := by
    simp [knockPassing]
  constructor
  · intro hi
    unfold knockSelect at hi
    split at hi
    · rename_i h
      obtain ⟨⟨j, hj⟩, ht, hq⟩ := (mem _).mp (Finset.min'_mem (knockPassing b q w) h)
      refine ⟨j, ?_⟩
      rw [hj]
      exact ⟨ht, hq, (Finset.mem_filter.mp hi).2⟩
    · exact (Finset.notMem_empty _ hi).elim
  · rintro ⟨j, ht, hq, hji⟩
    have hj : |w j| ∈ knockPassing b q w := (mem _).mpr ⟨⟨j, rfl⟩, ht, hq⟩
    have h : (knockPassing b q w).Nonempty := ⟨_, hj⟩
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


theorem knock_flip_gap (b : Bool) (q : ℝ) (w : Fin p → ℝ) (i : Fin p) {t : ℝ}
    (ht : 0 < t) (hi : w i ≤ -t) :
    knockGap b q (knockFlip i w) t =
      (if b then 1 else 0) + (((knockNeg w t).card : ℝ) - 1) -
      q * (((knockPos w t).card + 1 : ℕ) : ℝ) := by
  obtain ⟨hp, hn⟩ := knock_flip_counts w i ht hi
  simp only [knockGap, hp, ← hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

-- Choose the largest w k in A. A threshold selecting k after its flip is
-- below every -w i for i in A, so all those flips have the same counts there.
theorem knock_common_bound (b : Bool) (q : ℝ) (hq : 0 < q) (w : Fin p → ℝ) (A : Finset (Fin p))
    (hs : ∀ i ∈ A, i ∈ knockSelect b q (knockFlip i w)) :
    ∀ i ∈ A, (A.card : ℝ) ≤ q * knockDen b q (knockFlip i w) := by
  intro i hi
  obtain ⟨k, hk, hmax⟩ := A.exists_max_image w ⟨i, hi⟩
  obtain ⟨j, ht, hpass, hkj⟩ := (knock_select_iff b _ _ _).mp (hs k hk)
  rw [knock_flip_abs] at ht hpass hkj
  have hkk : knockFlip k w k = -w k := by simp [knockFlip]
  rw [hkk] at hkj
  have hneg : ∀ a ∈ A, w a ≤ -|w j| := by
    intro a ha
    exact (hmax a ha).trans (by linarith)
  have hsub : A ⊆ knockNeg w |w j| :=
    fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg a ha⟩
  rw [knock_flip_gap b q w k ht (hneg k hk)] at hpass
  have hpos : knockPos (knockFlip i w) |w j| ⊆ knockSelect b q (knockFlip i w) := by
    intro a ha
    refine (knock_select_iff b _ _ _).mpr ⟨j, ?_⟩
    rw [knock_flip_abs, knock_flip_gap b q w i ht (hneg i hi)]
    exact ⟨ht, hpass, (Finset.mem_filter.mp ha).2⟩
  have hcount := Finset.card_le_card hpos
  rw [(knock_flip_counts w i ht (hneg i hi)).1] at hcount
  calc
    (A.card : ℝ) ≤ ((knockNeg w |w j|).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ q * knockDen b q (knockFlip i w) := by
      have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) hq.le
      unfold knockDen
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hpass ⊢
        rw [mul_add, mul_one_div, div_self hq.ne']
        linarith
      · simp only [↓reduceIte] at hpass ⊢
        exact le_trans (by linarith : ((knockNeg w |w j|).card : ℝ) ≤
          q * ((knockSelect true q (knockFlip i w)).card : ℝ))
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hq.le)

theorem knock_flip_sum (b : Bool) (H : Finset (Fin p)) (q : ℝ) (hq : 0 < q) (w : Fin p → ℝ) :
    (∑ i ∈ H, knockShare b q i (knockFlip i w)) ≤ q := by
  let A := H.filter (fun i => i ∈ knockSelect b q (knockFlip i w))
  have hs : ∀ i ∈ A, i ∈ knockSelect b q (knockFlip i w) :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have heq : (∑ i ∈ H, knockShare b q i (knockFlip i w)) =
      ∑ i ∈ A, 1 / knockDen b q (knockFlip i w) := by
    unfold A
    simp only [Finset.sum_filter, knockShare]
  rw [heq]
  by_cases ha : A.Nonempty
  · have hcard : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
    calc
      (∑ i ∈ A, 1 / knockDen b q (knockFlip i w)) ≤ ∑ _i ∈ A, q / (A.card : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [div_le_div_iff₀ (knock_den_pos b _ hq _) hcard, one_mul]
        exact knock_common_bound b q hq w A hs i hi
      _ = q := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.sum_empty]
    exact hq.le

theorem knock_fdp_sum (b : Bool) (H : Finset (Fin p)) (q : ℝ) (w : Fin p → ℝ) :
    knockFDP b H q w = ∑ i ∈ H, knockShare b q i w := by
  rw [knockFDP, Finset.natCast_card_filter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ knockSelect b q w <;> simp [knockShare, hi]

theorem knock_flip_meas (i : Fin p) : Measurable (knockFlip i) := by
  apply Measurable.of_eval
  intro j
  by_cases he : j = i
  · simp only [knockFlip, he, ↓reduceIte]
    exact (measurable_pi_apply i).neg
  · simp only [knockFlip, he, ↓reduceIte]
    exact measurable_pi_apply j

theorem knock_gap_meas (b : Bool) (q : ℝ) (j : Fin p) :
    Measurable (fun w : Fin p → ℝ => knockGap b q w |w j|) := by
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
  exact (measurable_const.add hn).sub (measurable_const.mul hp)

theorem knock_select_meas (b : Bool) (q : ℝ) (i : Fin p) :
    MeasurableSet {w : Fin p → ℝ | i ∈ knockSelect b q w} := by
  simp only [knock_select_iff, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have ht : Measurable (fun w : Fin p → ℝ => |w j|) :=
    (continuous_apply j).abs.measurable
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) ht).inter
    ((measurableSet_le (knock_gap_meas b q j) (measurable_const (a := (0 : ℝ)))).inter
      (measurableSet_le ht (measurable_pi_apply i)))

theorem knock_share_meas (b : Bool) (q : ℝ) (i : Fin p) : Measurable (knockShare b q i) := by
  have hcard : Measurable (fun w : Fin p → ℝ => ((knockSelect b q w).card : ℝ)) := by
    have hsum (w : Fin p → ℝ) : ((knockSelect b q w).card : ℝ) =
        ∑ k : Fin p, if k ∈ knockSelect b q w then (1 : ℝ) else 0 := by
      simp
    simp_rw [hsum]
    exact Finset.measurable_fun_sum _ fun k _ =>
      Measurable.ite (knock_select_meas b q k) measurable_const measurable_const
  have hd : Measurable (knockDen (p := p) b q) := by
    cases b
    · exact hcard.add (measurable_const (a := 1 / q))
    · exact hcard.max (measurable_const (a := (1 : ℝ)))
  exact Measurable.ite (knock_select_meas b q i)
    ((measurable_const (a := (1 : ℝ))).div hd) measurable_const

theorem knock_share_integrable (b : Bool) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (W : Ω → Fin p → ℝ)
    (hm : Measurable W) (q : ℝ) (hq : 0 < q) (i : Fin p) :
    Integrable (fun x => knockShare b q i (W x)) P := by
  have hd0 : 0 < min 1 (1 / q) := lt_min zero_lt_one (one_div_pos.mpr hq)
  refine Integrable.of_bound ((knock_share_meas b q i).comp hm).aestronglyMeasurable (1 / min 1 (1 / q)) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖knockShare b q i (W x)‖ ≤ 1 / min 1 (1 / q)
  unfold knockShare
  split
  · have hd := knock_den_pos b q hq (W x)
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd)]
    exact one_div_le_one_div_of_le hd0 (knock_den_bound b q (W x))
  · rw [norm_zero]
    exact (one_div_pos.mpr hd0).le

theorem knock_fdr (b : Bool) :
  ∀ (p : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (W : Ω → Fin p → ℝ) (H : Finset (Fin p)) (q : ℝ),
    Measurable W → 0 < q →
    (∀ i ∈ H, P.map (knockFlip i ∘ W) = P.map W) →
    (∫ x, knockFDP b H q (W x) ∂P) ≤ ∫ _x, q ∂P := by
  intro p Ω m P ip W H q hm hq hs
  have hm' (i : Fin p) : Measurable (knockFlip i ∘ W) := (knock_flip_meas i).comp hm
  let f := fun (i : Fin p) (x : Ω) => knockShare b q i (W x)
  let g := fun (i : Fin p) (x : Ω) => knockShare b q i (knockFlip i (W x))
  have hf : ∀ i ∈ H, Integrable (f i) P :=
    fun i _ => knock_share_integrable b P W hm q hq i
  have hg : ∀ i ∈ H, Integrable (g i) P :=
    fun i _ => knock_share_integrable b P _ (hm' i) q hq i
  have heq (i : Fin p) (hi : i ∈ H) : (∫ x, f i x ∂P) = ∫ x, g i x ∂P := by
    calc
      (∫ x, f i x ∂P) = ∫ w, knockShare b q i w ∂P.map W :=
        (integral_map hm.aemeasurable (knock_share_meas b q i).aestronglyMeasurable).symm
      _ = ∫ w, knockShare b q i w ∂P.map (knockFlip i ∘ W) := by rw [hs i hi]
      _ = ∫ x, g i x ∂P :=
        integral_map (hm' i).aemeasurable (knock_share_meas b q i).aestronglyMeasurable
  calc
    (∫ x, knockFDP b H q (W x) ∂P) = ∫ x, ∑ i ∈ H, f i x ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => knock_fdp_sum b H q (W x))
    _ = ∑ i ∈ H, ∫ x, f i x ∂P := integral_finsetSum H hf
    _ = ∑ i ∈ H, ∫ x, g i x ∂P := Finset.sum_congr rfl heq
    _ = ∫ x, ∑ i ∈ H, g i x ∂P := (integral_finsetSum H hg).symm
    _ ≤ ∫ _x, q ∂P :=
      integral_mono (integrable_finsetSum H hg) (integrable_const q) fun x =>
        knock_flip_sum b H q hq (W x)


-- L1222-1224,1484-1495. An observed row is (X,Y). An augmented row also
-- contains the knockoff vector, which is discarded by mxXY.
abbrev MxObs (p : ℕ) := (Fin p → ℝ) × ℝ
abbrev MxPair (p : ℕ) := (Fin p → ℝ) × (Fin p → ℝ)
abbrev MxRow (p : ℕ) := MxPair p × ℝ
abbrev MxData (n p : ℕ) := Fin n → MxRow p

def mxXY (r : MxRow p) : MxObs p := (r.1.1, r.2)

theorem mxXY_meas : Measurable (mxXY (p := p)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

theorem mxX_marginal (P : Measure (MxRow p)) :
    (P.map mxXY).map Prod.fst = (P.map Prod.fst).map Prod.fst := by
  calc
    _ = P.map (Prod.fst ∘ mxXY) := Measure.map_map measurable_fst mxXY_meas
    _ = P.map (Prod.fst ∘ Prod.fst) := rfl
    _ = _ := (Measure.map_map measurable_fst measurable_fst).symm

noncomputable def mxSwap (s : Finset (Fin p)) (z : MxPair p) : MxPair p :=
  (fun j => if j ∈ s then z.2 j else z.1 j,
   fun j => if j ∈ s then z.1 j else z.2 j)

theorem mxSwap_meas (s : Finset (Fin p)) : Measurable (mxSwap s) := by
  unfold mxSwap
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ s
    · simp only [hj, ↓reduceIte]
      exact (measurable_pi_apply j).comp measurable_snd
    · simp only [hj, ↓reduceIte]
      exact (measurable_pi_apply j).comp measurable_fst
  · apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ s
    · simp only [hj, ↓reduceIte]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp only [hj, ↓reduceIte]
      exact (measurable_pi_apply j).comp measurable_snd

-- Def 2.1. For each response event B, a version of P(Y ∈ B | X) can be
-- chosen to depend only on X with coordinate j omitted.
def mxGivenX (μ : Measure (MxObs p)) (B : Set ℝ) (g : (Fin p → ℝ) → ℝ≥0∞) : Prop :=
  Measurable g ∧ ∀ A : Set (Fin p → ℝ), MeasurableSet A →
    μ (A ×ˢ B) = ∫⁻ x in A, g x ∂(μ.map Prod.fst)

def mxNull (μ : Measure (MxObs p)) (j : Fin p) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → ∃ g, mxGivenX μ B g ∧
    ∀ x x' : Fin p → ℝ, (∀ k, k ≠ j → x k = x' k) → g x = g x'

-- Def 3.1. The same conditional probability given X is valid given (X,Xtilde).
def mxKnockoffs (P : Measure (MxRow p)) : Prop :=
  (∀ s : Finset (Fin p), (P.map Prod.fst).map (mxSwap s) = P.map Prod.fst) ∧
  ∀ B : Set ℝ, MeasurableSet B → ∃ g, mxGivenX (P.map mxXY) B g ∧
    ∀ A : Set (MxPair p), MeasurableSet A →
      P (A ×ˢ B) = ∫⁻ z in A, g z.1 ∂(P.map Prod.fst)

noncomputable def mxRowSwap (s : Finset (Fin p)) (r : MxRow p) : MxRow p :=
  (mxSwap s r.1, r.2)

theorem mxRowSwap_meas (s : Finset (Fin p)) : Measurable (mxRowSwap s) :=
  ((mxSwap_meas s).comp measurable_fst).prodMk measurable_snd

-- Lemma 3.2, singleton case. Match conditional versions almost everywhere,
-- then transport the integral using exchangeability of the pair alone.
theorem mxRow_law (P : Measure (MxRow p)) [IsProbabilityMeasure P]
    (hK : mxKnockoffs P) (j : Fin p) (hj : mxNull (P.map mxXY) j) :
    P.map (mxRowSwap {j}) = P := by
  apply Measure.ext_prod
  intro A B hA hB
  obtain ⟨f, ⟨hf, hfX⟩, hfK⟩ := hK.2 B hB
  obtain ⟨g, ⟨hg, hgX⟩, hgJ⟩ := hj B hB
  have hfg : f =ᵐ[(P.map Prod.fst).map Prod.fst] g := by
    rw [← mxX_marginal P]
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg
    intro D hD _
    rw [← hfX D hD, ← hgX D hD]
  have heq : ∀ᵐ z ∂(P.map Prod.fst), f z.1 = g z.1 :=
    ae_of_ae_map (p := fun x => f x = g x) measurable_fst.aemeasurable hfg
  have hgK (D : Set (MxPair p)) (hD : MeasurableSet D) :
      P (D ×ˢ B) = ∫⁻ z in D, g z.1 ∂(P.map Prod.fst) := by
    rw [hfK D hD]
    exact lintegral_congr_ae (ae_restrict_of_ae heq)
  rw [Measure.map_apply (mxRowSwap_meas _) (hA.prod hB)]
  change P ((mxSwap {j} ⁻¹' A) ×ˢ B) = P (A ×ˢ B)
  rw [hgK _ ((mxSwap_meas _) hA), hgK A hA]
  calc
    _ = ∫⁻ z in mxSwap {j} ⁻¹' A, g (mxSwap {j} z).1 ∂(P.map Prod.fst) := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun z => hgJ _ _ ?_)
      intro k hk
      simp [mxSwap, hk]
    _ = ∫⁻ z in A, g z.1 ∂((P.map Prod.fst).map (mxSwap {j})) :=
      (setLIntegral_map hA (hg.comp measurable_fst) (mxSwap_meas _)).symm
    _ = _ := by rw [hK.1]

variable {n : ℕ}

noncomputable def mxCols (s : Finset (Fin p)) (d : MxData n p) : MxData n p :=
  fun a => mxRowSwap s (d a)

theorem mxCols_meas (s : Finset (Fin p)) : Measurable (mxCols (n := n) s) :=
  Measurable.of_eval fun a => (mxRowSwap_meas s).comp (measurable_pi_apply a)

-- [REPAIR] IMPLICIT_GUARD: L1484-1495,1516-1518. Lemma 3.2 uses independent augmented rows. Knockoff mechanisms may vary by row, while all observed (X,Y) pairs are i.i.d. from μ.
noncomputable def mxSample (n : ℕ) (P : Fin n → Measure (MxRow p)) : Measure (MxData n p) :=
  Measure.pi P

-- L558-568,1222-1224,1484-1488. Projecting away the knockoffs gives
-- exactly the n-fold product of one (X,Y) law, including for n = 0.
theorem mxSample_iid (μ : Measure (MxObs p))
    (P : Fin n → Measure (MxRow p)) [∀ a, IsProbabilityMeasure (P a)]
    (hμ : ∀ a, (P a).map mxXY = μ) :
    (mxSample n P).map (fun d a => mxXY (d a)) = Measure.pi (fun _ : Fin n => μ) := by
  unfold mxSample
  rw [Measure.pi_map_pi (μ := P) (f := fun _ => mxXY)
    (fun _ => mxXY_meas.aemeasurable)]
  exact congrArg Measure.pi (funext hμ)

noncomputable def mxY (d : MxData n p) : Fin n → ℝ := fun a => (d a).2

theorem mxY_meas : Measurable (mxY (n := n) (p := p)) :=
  Measurable.of_eval fun a => measurable_snd.comp (measurable_pi_apply a)

-- Lemma 3.2 for any subset. This is equality of the joint laws including y.
theorem mxRow_subset (P : Measure (MxRow p)) [IsProbabilityMeasure P]
    (hK : mxKnockoffs P) (s : Finset (Fin p)) (hs : ∀ j ∈ s, mxNull (P.map mxXY) j) :
    P.map (mxRowSwap s) = P := by
    induction s using Finset.induction_on with
    | empty =>
      have h : mxRowSwap (p := p) ∅ = id := by
        funext r
        simp [mxRowSwap, mxSwap]
      rw [h, Measure.map_id]
    | @insert j t hj ih =>
      have he : mxRowSwap (insert j t) = mxRowSwap {j} ∘ mxRowSwap t := by
        funext r
        apply Prod.ext
        · apply Prod.ext <;> funext k <;> by_cases hk : k = j <;>
            simp [Function.comp, mxRowSwap, mxSwap, hk, hj]
        · rfl
      rw [he, ← Measure.map_map (mxRowSwap_meas _) (mxRowSwap_meas _),
          ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))]
      exact mxRow_law P hK j (hs j (Finset.mem_insert_self _ _))

theorem mxCols_law (n : ℕ) (P : Fin n → Measure (MxRow p)) [∀ a, IsProbabilityMeasure (P a)]
    (hK : ∀ a, mxKnockoffs (P a)) (s : Finset (Fin p))
    (hs : ∀ j ∈ s, ∀ a, mxNull ((P a).map mxXY) j) :
    (mxSample n P).map (mxCols s) = mxSample n P := by
  unfold mxSample mxCols
  rw [Measure.pi_map_pi (μ := P) (f := fun _ => mxRowSwap s)
    (fun _ => (mxRowSwap_meas s).aemeasurable)]
  exact congrArg Measure.pi (funext fun a =>
    mxRow_subset (P a) (hK a) s (fun j hj => hs j hj a))

-- Eq. antisymmetry, L1564-1568, with no sufficiency assumption.
def mxAnti (W : MxData n p → Fin p → ℝ) : Prop :=
  ∀ s d j, W (mxCols s d) j = if j ∈ s then -W d j else W d j

-- Lemma 3.3 in the sign-invariance form used by its proof. Every fixed
-- null-subset flip preserves the law even on arbitrary response events.
theorem mxFlip_law (P : Fin n → Measure (MxRow p)) [∀ a, IsProbabilityMeasure (P a)]
    (hK : ∀ a, mxKnockoffs (P a)) (W : MxData n p → Fin p → ℝ) (hm : Measurable W)
    (ha : mxAnti W) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B)
    (s : Finset (Fin p)) (hs : ∀ j ∈ s, ∀ a, mxNull ((P a).map mxXY) j) :
    ((mxSample n P).restrict (mxY ⁻¹' B)).map
      (fun d j => if j ∈ s then -W d j else W d j) =
    ((mxSample n P).restrict (mxY ⁻¹' B)).map W := by
  have he : (fun d j => if j ∈ s then -W d j else W d j) = W ∘ mxCols s :=
    funext fun d => funext fun j => (ha s d j).symm
  have hr : ((mxSample n P).restrict (mxY ⁻¹' B)).map (mxCols s) =
      (mxSample n P).restrict (mxY ⁻¹' B) := by
    calc
      _ = ((mxSample n P).map (mxCols s)).restrict (mxY ⁻¹' B) :=
        (Measure.restrict_map (mxCols_meas s) (mxY_meas hB)).symm
      _ = _ := by rw [mxCols_law n P hK s hs]
  rw [he, ← Measure.map_map hm (mxCols_meas _), hr]

-- The two ratios in L1723-1724 and L1735-1736. Testing the integrals on
-- every response event expresses the conditional inequalities a.s.
-- [REPAIR] SAFE_GENERALIZATION: L1721-1740. We additionally prove
-- integrability of each ratio, so the expected values are well-defined.
def mxControl (P : Fin n → Measure (MxRow p)) (W : MxData n p → Fin p → ℝ)
    (H : Finset (Fin p)) (q : ℝ) (b : Bool) : Prop :=
  Integrable (fun d => knockFDP b H q (W d)) (mxSample n P) ∧
  (∫ d, knockFDP b H q (W d) ∂(mxSample n P)) ≤ q ∧
  ∀ B : Set (Fin n → ℝ), MeasurableSet B →
    (∫ d in mxY ⁻¹' B, knockFDP b H q (W d) ∂(mxSample n P)) ≤
      ∫ _d in mxY ⁻¹' B, q ∂(mxSample n P)

-- Theorem 3.4. Under mxSample the observed (X,Y) pairs are i.i.d. from μ
-- by mxSample_iid. Def 2.1 fixes H from this single population law.
-- [REPAIR] IMPLICIT_GUARD: L1551-1568,1718-1740. Statistics are measurable
-- and q is positive since the modified denominator uses 1/q.
def claim_1 : Prop :=
  ∀ (n p : ℕ) (μ : Measure (MxObs p)) [IsProbabilityMeasure μ]
    (P : Fin n → Measure (MxRow p)) [∀ a, IsProbabilityMeasure (P a)]
    (W : MxData n p → Fin p → ℝ) (H : Finset (Fin p)) (q : ℝ),
    (∀ a, (P a).map mxXY = μ) → (∀ a, mxKnockoffs (P a)) →
    (∀ j, j ∈ H ↔ mxNull μ j) →
    Measurable W → mxAnti W → 0 < q →
    mxControl P W H q false ∧ mxControl P W H q true

theorem prove_claim_1 : claim_1 := by
  intro n p μ hμprob P hP W H q hμ hK hH hm ha hq
  have : IsProbabilityMeasure (mxSample n P) := by unfold mxSample; infer_instance
  have hc (b : Bool) : mxControl P W H q b := by
    have hcB (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
        (∫ d in mxY ⁻¹' B, knockFDP b H q (W d) ∂(mxSample n P)) ≤
          ∫ _d in mxY ⁻¹' B, q ∂(mxSample n P) := by
      refine knock_fdr b p (MxData n p) _ W H q hm hq ?_
      intro j hj
      have hj' : ∀ k ∈ ({j} : Finset (Fin p)), ∀ a, mxNull ((P a).map mxXY) k := by
        intro k hk a
        rw [Finset.mem_singleton.mp hk, hμ a]
        exact (hH j).mp hj
      have he : knockFlip j ∘ W = (fun d k => if k ∈ ({j} : Finset (Fin p))
          then -W d k else W d k) := by
        funext d k
        simp [knockFlip]
      rw [he]
      exact mxFlip_law P hK W hm ha B hB {j} hj'
    refine ⟨?_, by simpa using hcB Set.univ MeasurableSet.univ, hcB⟩
    simp_rw [knock_fdp_sum]
    exact integrable_finsetSum H fun j _ => knock_share_integrable b _ W hm q hq j
  exact ⟨hc false, hc true⟩

end Audit.A11452
