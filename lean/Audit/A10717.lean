import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10717

open MeasureTheory Finset
open scoped BigOperators

-- n is the total number of data points, and t is the designated test position.
-- Raw weights include a 1 at t. The independent draw of K uses their normalization.
noncomputable def normCP {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i / ∑ j, w j

noncomputable def lowerMassCP {n : ℕ} (p r : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, if r i < x then p i else 0

def passesCP {n : ℕ} (p : Fin n → ℝ) (t k : Fin n) (a : ℝ) : Set (Fin n → ℝ) :=
  {r | lowerMassCP p (r ∘ Equiv.swap k t) (r k) < a}

noncomputable def totalCP {n : ℕ} (p : Fin n → ℝ) (t : Fin n) (a : ℝ) (r : Fin n → ℝ) : ℝ :=
  ∑ k, (passesCP p t k a).indicator (fun _ => p k) r

-- Membership below the smallest weighted quantile, including its endpoint.
-- Positions missing from S carry their mass at +∞.
def leQuantCP {n : ℕ} (p r : Fin n → ℝ) (S : Finset (Fin n)) (a x : ℝ) : Prop :=
  ∀ q : ℝ, a ≤ (∑ i ∈ S, if r i ≤ q then p i else 0) → x ≤ q


theorem weightsCP {n : ℕ} (w : Fin n → ℝ) (t : Fin n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (ht : w t = 1) :
    (∀ i, 0 ≤ normCP w i) ∧ (∑ i, normCP w i) = 1 ∧
    (∀ i, normCP w i ≤ normCP w t) ∧ 0 < normCP w t := by
  have ht' : 0 < w t := by rw [ht]; exact zero_lt_one
  have hpos : 0 < ∑ j, w j :=
    ht'.trans_le (Finset.single_le_sum (f := w) (fun j _ => (hw j).1) (Finset.mem_univ t))
  unfold normCP
  refine ⟨fun i => div_nonneg (hw i).1 hpos.le, ?_, ?_, div_pos ht' hpos⟩
  · rw [← Finset.sum_div, div_self hpos.ne']
  · intro i
    exact div_le_div_of_nonneg_right ((hw i).2.trans_eq ht.symm) hpos.le

theorem quantCP {n : ℕ} (p r : Fin n → ℝ) (S : Finset (Fin n))
    (i : Fin n) (a : ℝ) (hp : ∀ j, 0 ≤ p j) (ha : 0 < a)
    (hS : ∀ j, j ≠ i → j ∈ S) :
    leQuantCP p r S a (r i) ↔ lowerMassCP p r (r i) < a := by
  let T := Finset.univ.filter (fun j => r j < r i)
  unfold leQuantCP lowerMassCP
  simp only [← Finset.sum_filter]
  change (∀ q : ℝ, a ≤ ∑ j ∈ S.filter (fun j => r j ≤ q), p j → r i ≤ q) ↔
    (∑ j ∈ T, p j) < a
  constructor
  · intro hh
    by_contra! hc
    have hn : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hc
      exact ha.not_ge hc
    obtain ⟨k, hk, hm⟩ := Finset.exists_max_image T r hn
    have hsub : T ⊆ S.filter (fun j => r j ≤ r k) := by
      intro j hj
      have hl : r j < r i := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨hS j (fun he => hl.ne (congrArg r he)), hm j hj⟩
    have hl : r k < r i := (Finset.mem_filter.mp hk).2
    exact hl.not_ge (hh (r k) (hc.trans (Finset.sum_le_sum_of_subset_of_nonneg
      hsub (fun j _ _ => hp j))))
  · intro h q hq
    by_contra! hl
    have hsub : S.filter (fun j => r j ≤ q) ⊆ T := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hj).2).trans_lt hl⟩
    exact h.not_ge (hq.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hp j)))

theorem measurableCP {n : ℕ} (p : Fin n → ℝ) (t k : Fin n) (a : ℝ) :
    MeasurableSet (passesCP p t k a) := by
  unfold passesCP lowerMassCP
  exact measurableSet_lt (Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply (Equiv.swap k t j))
      (measurable_pi_apply k)) measurable_const measurable_const) measurable_const

-- TV of the laws of complete real vectors, evaluated by inverse images of Borel sets.
noncomputable def tvCP {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (F G : Ω → Fin n → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ B : Set (Fin n → ℝ), MeasurableSet B ∧
    x = |P.real (F ⁻¹' B) - P.real (G ⁻¹' B)|}

theorem tvCP_bound {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (F G : Ω → Fin n → ℝ) (B : Set (Fin n → ℝ))
    (h : MeasurableSet B) :
    |P.real (F ⁻¹' B) - P.real (G ⁻¹' B)| ≤ tvCP P F G := by
  unfold tvCP
  refine le_csSup ?_ ⟨B, h, rfl⟩
  refine ⟨1, ?_⟩
  rintro x ⟨D, _, rfl⟩
  have ha : 0 ≤ P.real (F ⁻¹' D) := measureReal_nonneg
  have hb : 0 ≤ P.real (G ⁻¹' D) := measureReal_nonneg
  have hc : P.real (F ⁻¹' D) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hd : P.real (G ⁻¹' D) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact abs_le.mpr ⟨by linarith, by linarith⟩


-- Exact law of the independent finite index K and the data.
noncomputable def mixCP {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (p : Fin n → ℝ) (E : Fin n → Set Ω) : ℝ := ∑ k, p k * P.real (E k)

noncomputable def costCP {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (p : Fin n → ℝ) (t : Fin n) (F : Fin n → Ω → Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.erase t, p k * tvCP P (F t) (F k)

theorem compareCP {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (p : Fin n → ℝ) (t : Fin n) (a : ℝ)
    (F : Fin n → Ω → Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hf : Measurable (F t)) :
    Integrable (fun z => totalCP p t a (F t z)) P ∧
    |(∫ z, totalCP p t a (F t z) ∂P) -
      mixCP P p (fun k => F k ⁻¹' passesCP p t k a)| ≤ costCP P p t F := by
  let B := fun k => passesCP p t k a
  let E := fun k => F t ⁻¹' B k
  let g := fun k => (E k).indicator (fun _ => p k)
  have hm (k) : MeasurableSet (E k) := hf (measurableCP p t k a)
  have hi : ∀ k ∈ Finset.univ, Integrable (g k) P :=
    fun k _ => (integrable_const (p k)).indicator (hm k)
  have hsum : (fun z => totalCP p t a (F t z)) = (fun z => ∑ k, g k z) := by
    funext z
    unfold totalCP
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : F t z ∈ passesCP p t k a
    · exact (Set.indicator_of_mem h _).trans
        (Set.indicator_of_mem (show z ∈ E k from h) (fun _ => p k)).symm
    · exact (Set.indicator_of_notMem h _).trans
        (Set.indicator_of_notMem (show z ∉ E k from h) (fun _ => p k)).symm
  refine ⟨hsum.symm ▸ integrable_finsetSum _ hi, ?_⟩
  have he : (∫ z, totalCP p t a (F t z) ∂P) = ∑ k, p k * P.real (E k) := by
    rw [hsum, integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (integral_indicator_const (μ := P) (p k) (hm k)).trans (mul_comm _ _)
  rw [he]
  unfold mixCP costCP
  rw [← Finset.sum_sub_distrib]
  let b := fun k => p k * P.real (E k) - p k * P.real (F k ⁻¹' B k)
  have ht : b t = 0 := sub_self _
  change |∑ k, b k| ≤ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), ht, add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  unfold b
  rw [← mul_sub, abs_mul, abs_of_nonneg (hp k)]
  exact mul_le_mul_of_nonneg_left (tvCP_bound P (F t) (F k) (B k) (measurableCP p t k a)) (hp k)

theorem strictCP {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (c : ℝ) (hf : Integrable f P)
    (hl : ∀ᵐ z ∂P, f z < c) : (∫ z, f z ∂P) < c := by
  have hc : Integrable (fun _ : Ω => c) P := integrable_const c
  have hle : f ≤ᵐ[P] (fun _ => c) := hl.mono fun _ h => h.le
  have hlt : (∫ z, f z ∂P) < ∫ _z, c ∂P := by
    refine lt_of_le_of_ne (integral_mono_ae hf hc hle) ?_
    intro he
    have h := (integral_eq_iff_of_ae_le hf hc hle).mp he
    obtain ⟨z, hz, hz'⟩ := (hl.and h).exists
    exact hz.ne hz'
  simpa only [integral_const, probReal_univ, one_smul] using hlt


abbrev DataCP (X : Type) (n : ℕ) := Fin n → X × ℝ
abbrev FitCP (X T : Type) (n : ℕ) := (Fin n → X × ℝ × T) → X → ℝ

def fittedCP {X T : Type} {n : ℕ} (A : FitCP X T n) (tag : Fin n → T)
    (z : DataCP X n) : X → ℝ :=
  A (fun i => ((z i).1, (z i).2, tag i))

noncomputable def residualCP {X : Type} {n : ℕ} (z : DataCP X n) (m : X → ℝ)
    (i : Fin n) : ℝ := |(z i).2 - m (z i).1|

noncomputable def Rcp {X T : Type} {n : ℕ} (A : FitCP X T n) (tag : Fin n → T)
    (z : DataCP X n) : Fin n → ℝ := residualCP z (fittedCP A tag z)

noncomputable def scoresCP {X T : Type} {n : ℕ} (A : FitCP X T n) (tag : Fin n → T)
    (t k : Fin n) (z : DataCP X n) : Fin n → ℝ :=
  residualCP z (fittedCP A tag (z ∘ Equiv.swap k t))

-- Replace the unknown response, swap the observations before fitting,
-- retain the tags of the input slots and evaluate in original order.
def fullCP {X T : Type} {n : ℕ} (p : Fin n → ℝ) (t : Fin n) (a : ℝ)
    (A : FitCP X T n) (tag : Fin n → T) (k : Fin n) (z : DataCP X n) : Set ℝ :=
  {y | let s := scoresCP A tag t k (Function.update z t ((z t).1, y))
       leQuantCP p s Finset.univ a (s t)}

def splitCP {X : Type} {n : ℕ} (p : Fin n → ℝ) (t : Fin n) (a : ℝ)
    (m : X → ℝ) (z : DataCP X n) : Set ℝ :=
  {y | leQuantCP p (residualCP z m) (Finset.univ.erase t) a |y - m (z t).1|}

noncomputable def lawCP {X T : Type} {n : ℕ} (A : FitCP X T n) (tag : Fin n → T)
    (t k : Fin n) (z : DataCP X n) : Fin n → ℝ :=
  Rcp A tag (z ∘ Equiv.swap k t)

theorem at_testCP {X T : Type} {n : ℕ} (A : FitCP X T n)
    (tag : Fin n → T) (t : Fin n) : lawCP A tag t t = Rcp A tag := by
  funext z
  simp [lawCP]

theorem score_permCP {X T : Type} {n : ℕ} (A : FitCP X T n) (tag : Fin n → T)
    (t k : Fin n) (z : DataCP X n) :
    scoresCP A tag t k z = lawCP A tag t k z ∘ Equiv.swap k t := by
  funext i
  simp [scoresCP, lawCP, Rcp, residualCP]

theorem coverCP {X T : Type} {n : ℕ} (p : Fin n → ℝ) (t : Fin n) (a : ℝ)
    (A : FitCP X T n) (tag : Fin n → T) (k : Fin n)
    (hp : ∀ i, 0 ≤ p i) (ha : 0 < a) :
    {z : DataCP X n | (z t).2 ∈ fullCP p t a A tag k z} =
      lawCP A tag t k ⁻¹' passesCP p t k a := by
  ext z
  have eu : Function.update z t ((z t).1, (z t).2) = z := Function.update_eq_self t z
  change leQuantCP p (scoresCP A tag t k (Function.update z t ((z t).1, (z t).2)))
    Finset.univ a (scoresCP A tag t k (Function.update z t ((z t).1, (z t).2)) t) ↔
    lowerMassCP p (lawCP A tag t k z ∘ Equiv.swap k t) (lawCP A tag t k z k) < a
  rw [eu, quantCP _ _ _ _ _ hp ha (fun j _ => Finset.mem_univ j), score_permCP]
  simp

theorem sameCP {X : Type} {n : ℕ} (p : Fin n → ℝ) (t : Fin n) (a : ℝ)
    (m : X → ℝ) (k : Fin n) (hp : ∀ i, 0 ≤ p i) (ha : 0 < a) :
    {z : DataCP X n | (z t).2 ∈ fullCP p t a (fun _ => m) (fun _ => ()) k z} =
      {z : DataCP X n | (z t).2 ∈ splitCP p t a m z} := by
  ext z
  have eu : Function.update z t ((z t).1, (z t).2) = z := Function.update_eq_self t z
  simp only [fullCP, splitCP, Set.mem_ofPred_eq, eu, scoresCP, fittedCP]
  change leQuantCP p (residualCP z m) Finset.univ a (residualCP z m t) ↔
    leQuantCP p (residualCP z m) (Finset.univ.erase t) a (residualCP z m t)
  rw [quantCP _ _ _ _ _ hp ha (fun j _ => Finset.mem_univ j),
      quantCP _ _ _ _ _ hp ha (fun j h => Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)]


-- After reindexing the strict lower tail, the term at k vanishes and only t
-- can contribute to the change of mass.
private theorem swapDiffCP {n : ℕ} (p r : Fin n → ℝ) (t k : Fin n) :
    lowerMassCP p r (r k) - lowerMassCP p (r ∘ Equiv.swap k t) (r k) =
      if r t < r k then p t - p k else 0 := by
  have reindex : lowerMassCP p (r ∘ Equiv.swap k t) (r k) =
      ∑ i, if r i < r k then p (Equiv.swap k t i) else 0 := by
    unfold lowerMassCP
    rw [← Equiv.sum_comp (Equiv.swap k t)
      (fun i => if r i < r k then p (Equiv.swap k t i) else 0)]
    simp [Function.comp_apply]
  rw [reindex]
  unfold lowerMassCP
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
  · rw [Equiv.swap_apply_right]
    split <;> simp
  · intro i _ hit
    by_cases hik : i = k
    · subst i
      simp
    rw [Equiv.swap_apply_of_ne_of_ne hik hit, sub_self]
  · simp

theorem lowerCP {n : ℕ} (p r : Fin n → ℝ) (t : Fin n) (a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hm : ∀ i, p i ≤ p t)
    (ha : a ≤ 1) : a ≤ totalCP p t a r := by
  classical
  let bad := Finset.univ.filter (fun i => r ∉ passesCP p t i a)
  by_cases hb : bad.Nonempty
  · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image bad r hb
    have hfail : a ≤ lowerMassCP p (r ∘ Equiv.swap k t) (r k) :=
      le_of_not_gt (Finset.mem_filter.mp hk).2
    calc
      a ≤ lowerMassCP p r (r k) := by
        have hd := swapDiffCP p r t k
        split at hd <;> linarith [hm k]
      _ ≤ totalCP p t a r := by
        unfold lowerMassCP totalCP
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : r ∈ passesCP p t i a
        · rw [Set.indicator_of_mem hi]
          split
          · exact le_rfl
          · exact hp i
        · have hki := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          rw [ite_eq_right (not_lt_of_ge hki), Set.indicator_of_notMem hi]
  · have hall (i : Fin n) : r ∈ passesCP p t i a := by
      by_contra hi
      exact hb ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    calc
      a ≤ 1 := ha
      _ = ∑ i, p i := hs.symm
      _ = totalCP p t a r := by
        unfold totalCP
        apply Finset.sum_congr rfl
        intro i _
        rw [Set.indicator_of_mem (hall i)]

theorem upperCP {n : ℕ} (p r : Fin n → ℝ) (t : Fin n) (a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, p i ≤ p t) (ha : 0 < a)
    (hinj : Function.Injective r) : totalCP p t a r < a + p t := by
  classical
  let good := Finset.univ.filter (fun i => r ∈ passesCP p t i a)
  by_cases hg : good.Nonempty
  · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image good r hg
    have hpass : lowerMassCP p (r ∘ Equiv.swap k t) (r k) < a :=
      (Finset.mem_filter.mp hk).2
    have hsingle : (∑ i : Fin n, if i = k then p k else 0) = p k := by simp
    calc
      totalCP p t a r ≤ ∑ i : Fin n,
          ((if r i < r k then p i else 0) + (if i = k then p k else 0)) := by
        unfold totalCP
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : r ∈ passesCP p t i a
        · rw [Set.indicator_of_mem hi]
          by_cases hik : i = k
          · subst i
            simp
          have hle := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          have hlt : r i < r k := lt_of_le_of_ne hle (hinj.ne hik)
          rw [ite_eq_left hlt, ite_eq_right hik, add_zero]
        · rw [Set.indicator_of_notMem hi]
          apply add_nonneg
          · split
            · exact hp i
            · exact le_rfl
          · split
            · exact hp k
            · exact le_rfl
      _ = lowerMassCP p r (r k) + p k := by
        rw [Finset.sum_add_distrib, hsingle, lowerMassCP]
      _ < a + p t := by
        have hd := swapDiffCP p r t k
        split at hd <;> linarith [hm k]
  · have hzero : totalCP p t a r = 0 := by
      unfold totalCP
      apply Finset.sum_eq_zero
      intro i _
      apply Set.indicator_of_notMem
      intro hi
      exact hg ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    rw [hzero]
    exact add_pos_of_pos_of_nonneg ha (hp t)


noncomputable def coverageCP {X T : Type} [MeasurableSpace X] {n : ℕ}
    (P : Measure (DataCP X n)) (p : Fin n → ℝ) (t : Fin n) (a : ℝ)
    (A : FitCP X T n) (tag : Fin n → T) : ℝ :=
  mixCP P p (fun k => {z | (z t).2 ∈ fullCP p t a A tag k z})

-- Writing the a.s. condition under the independent finite draw as a condition
-- on each atom of positive weight avoids any restriction on null branches.
def distinctCP {X T : Type} [MeasurableSpace X] {n : ℕ}
    (P : Measure (DataCP X n)) (p : Fin n → ℝ) (t : Fin n)
    (A : FitCP X T n) (tag : Fin n → T) : Prop :=
  ∀ k, 0 < p k → ∀ᵐ z ∂P, Function.Injective (scoresCP A tag t k z)

theorem measurableFullCP {X T : Type} [MeasurableSpace X] {n : ℕ}
    (p : Fin n → ℝ) (t k : Fin n) (a : ℝ) (A : FitCP X T n) (tag : Fin n → T)
    (hp : ∀ i, 0 ≤ p i) (ha : 0 < a) (hR : Measurable (Rcp A tag)) :
    MeasurableSet {z | (z t).2 ∈ fullCP p t a A tag k z} := by
  rw [coverCP p t a A tag k hp ha]
  have hk : Measurable (lawCP A tag t k) :=
    hR.comp (show Measurable (fun z : DataCP X n => z ∘ Equiv.swap k t) from
      Measurable.of_eval fun i => measurable_pi_apply (Equiv.swap k t i))
  exact hk (measurableCP p t k a)

theorem fullBoundsCP {X T : Type} [MeasurableSpace X] {n : ℕ}
    (P : Measure (DataCP X n)) [IsProbabilityMeasure P]
    (w : Fin n → ℝ) (t : Fin n) (a : ℝ) (A : FitCP X T n) (tag : Fin n → T)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (ht : w t = 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hR : Measurable (Rcp A tag)) :
    let p := normCP w
    let c := coverageCP P p t a A tag
    let d := costCP P p t (lawCP A tag t)
    a - d ≤ c ∧ (distinctCP P p t A tag → c < a + p t + d) := by
  obtain ⟨hp, hs, hm, hpt⟩ := weightsCP w t hw ht
  let p := normCP w
  let F := lawCP A tag t
  have hf : Measurable (F t) := by rw [show F t = _ from at_testCP A tag t]; exact hR
  have he : coverageCP P p t a A tag = mixCP P p (fun k => F k ⁻¹' passesCP p t k a) := by
    unfold coverageCP
    congr 1
    funext k
    exact coverCP p t a A tag k hp ha
  obtain ⟨hint, hv⟩ := compareCP P p t a F hp hf
  rw [← he] at hv
  obtain ⟨hl, hu⟩ := abs_le.mp hv
  let f := fun z => totalCP p t a (F t z)
  have hlo : a ≤ ∫ z, f z ∂P := by
    have hz : (∫ _z : DataCP X n, a ∂P) ≤ ∫ z, f z ∂P :=
      integral_mono (integrable_const a) hint (fun z => lowerCP p (F t z) t a hp hs hm ha')
    simpa only [integral_const, probReal_univ, one_smul] using hz
  change a - costCP P p t F ≤ coverageCP P p t a A tag ∧
    (distinctCP P p t A tag → coverageCP P p t a A tag < a + p t + costCP P p t F)
  constructor
  · dsimp only [f] at hlo
    linarith only [hlo,hu]
  · intro hd
    have hd' : ∀ᵐ z ∂P, Function.Injective (F t z) := by
      apply (hd t hpt).mono
      intro z hz
      simpa only [score_permCP, Equiv.swap_self, Equiv.coe_refl, Function.comp_id] using hz
    have hlt : (∫ z, f z ∂P) < a + p t :=
      strictCP P f _ hint (hd'.mono fun z hz => upperCP p (F t z) t a hp hm ha hz)
    dsimp only [f] at hlt
    linarith only [hlt,hl]


theorem splitBoundsCP {X : Type} [MeasurableSpace X] {n : ℕ}
    (P : Measure (DataCP X n)) [IsProbabilityMeasure P] (w : Fin n → ℝ)
    (t : Fin n) (a : ℝ) (m : X → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (ht : w t = 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hm : Measurable m) :
    let p := normCP w
    let c := P.real {z | (z t).2 ∈ splitCP p t a m z}
    let d := costCP P p t (lawCP (fun _ => m) (fun _ => ()) t)
    a - d ≤ c ∧ ((∀ᵐ z ∂P, Function.Injective (residualCP z m)) → c < a + p t + d) := by
  obtain ⟨hp, hs, _⟩ := weightsCP w t hw ht
  let p := normCP w
  let A : FitCP X Unit n := fun _ => m
  let tag := fun _ : Fin n => ()
  have hR : Measurable (Rcp A tag) := by
    refine Measurable.of_eval fun i => ?_
    have hz : Measurable (fun z : DataCP X n => z i) := measurable_pi_apply i
    exact (continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp
      (hz.snd.sub (hm.comp hz.fst))
  have h := fullBoundsCP P w t a A tag hw ht ha ha' hR
  have he : coverageCP P p t a A tag =
      P.real {z | (z t).2 ∈ splitCP p t a m z} := by
    unfold coverageCP mixCP
    calc
      _ = ∑ k, p k * P.real {z | (z t).2 ∈ splitCP p t a m z} := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact congrArg (fun e : Set (DataCP X n) => p k * P.real e) (sameCP p t a m k hp ha)
      _ = _ := by rw [← Finset.sum_mul, show (∑ k, p k) = 1 from hs, one_mul]
  dsimp only at h ⊢
  unfold p at he
  rw [he] at h
  exact ⟨h.1, fun hi => h.2 (fun _ _ => hi)⟩


-- [REPAIR] IMPLICIT_GUARD L606-607, 1041-1045. Take 0 ≤ α < 1 so the left quantile level is in (0,1], including the endpoint 1.
-- [REPAIR] IMPLICIT_GUARD L961-966, 1104-1114, 1131-1132. Require a measurable residual vector, as needed for its distribution and TV. No symmetry or independence of observations.
-- [REPAIR] SAFE_GENERALIZATION L860-864, 1014-1045. Index n counts all observations. Any designated test position t is allowed with raw weight 1, so in particular t may be last.
-- Theorem 2. The mixture over K includes the test point, the TV sum omits it.
def claim_1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (n : ℕ) (t : Fin n)
    (P : Measure (DataCP X n)) [IsProbabilityMeasure P] (w : Fin n → ℝ) (α : ℝ),
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → w t = 1 → 0 ≤ α → α < 1 →
    let p := normCP w
    (∀ (T : Type) (tag : Fin n → T) (A : FitCP X T n),
      (∀ d, Measurable (A d)) → Measurable (Rcp A tag) →
      1 - α - costCP P p t (lawCP A tag t) ≤ coverageCP P p t (1 - α) A tag) ∧
    (∀ m : X → ℝ, Measurable m →
      1 - α - costCP P p t (lawCP (fun _ => m) (fun _ => ()) t) ≤
        P.real {z | (z t).2 ∈ splitCP p t (1 - α) m z})

-- [REPAIR] IMPLICIT_GUARD L606-607, 1177-1185. Require 0 ≤ α < 1 for the left quantile and measurable residuals for their probability laws, as for Theorem 2.
-- [REPAIR] SAFE_GENERALIZATION L860-864, 1014-1045. n includes the test point t of raw weight 1, not necessarily in the last position.
-- Theorem 3. Keep the printed strict bound, using strictness a.s. in the integral.
def claim_2 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (n : ℕ) (t : Fin n)
    (P : Measure (DataCP X n)) [IsProbabilityMeasure P] (w : Fin n → ℝ) (α : ℝ),
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → w t = 1 → 0 ≤ α → α < 1 →
    let p := normCP w
    (∀ (T : Type) (tag : Fin n → T) (A : FitCP X T n),
      (∀ d, Measurable (A d)) → Measurable (Rcp A tag) → distinctCP P p t A tag →
      coverageCP P p t (1 - α) A tag < 1 - α + p t + costCP P p t (lawCP A tag t)) ∧
    (∀ m : X → ℝ, Measurable m → (∀ᵐ z ∂P, Function.Injective (residualCP z m)) →
      P.real {z | (z t).2 ∈ splitCP p t (1 - α) m z} <
        1 - α + p t + costCP P p t (lawCP (fun _ => m) (fun _ => ()) t))

theorem prove_claim_1 : claim_1 := by
  intro X _ n t P _ w α hw ht hα hα'
  have ha := sub_pos.mpr hα'
  have hb := sub_le_self (1:ℝ) hα
  exact ⟨fun _ tag A _ hr => (fullBoundsCP P w t _ A tag hw ht ha hb hr).1,
    fun m hm => (splitBoundsCP P w t _ m hw ht ha hb hm).1⟩

theorem prove_claim_2 : claim_2 := by
  intro X _ n t P _ w α hw ht hα hα'
  have ha := sub_pos.mpr hα'
  have hb := sub_le_self (1:ℝ) hα
  exact ⟨fun _ tag A _ hr => (fullBoundsCP P w t _ A tag hw ht ha hb hr).2,
    fun m hm => (splitBoundsCP P w t _ m hw ht ha hb hm).2⟩

end Audit.A10717
