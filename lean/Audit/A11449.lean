import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11449

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

abbrev SampleCS (X : Type) (n : ℕ) := Fin n → X × ℝ
abbrev ScoreCS (X : Type) := X × ℝ → Multiset (X × ℝ) → ℝ

-- In auxiliary lemmas n counts all observations. The corollary uses n + 1 and Fin.last n.
def scoresCS {X : Type} {n : ℕ} (S : ScoreCS X) (z : SampleCS X n) (i : Fin n) : ℝ :=
  S (z i) ((Finset.univ.erase i).val.map z)

noncomputable def rawCS {X : Type} {n : ℕ} (w : X → ℝ) (z : SampleCS X n) (i : Fin n) : ℝ :=
  w (z i).1

noncomputable def normCS {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i / ∑ j, v j

-- x ≤ inf {q | F(q) ≥ a}. Each finite q omits the atom of mass p t at +∞.
-- If no finite q qualifies, the quantile is +∞ and every finite score passes.
def leQuantCS {n : ℕ} (p r : Fin n → ℝ) (t : Fin n) (a x : ℝ) : Prop :=
  ∀ q : ℝ, a ≤ (∑ j ∈ Finset.univ.erase t, if r j ≤ q then p j else 0) → x ≤ q

def bandCS {X : Type} {n : ℕ} (S : ScoreCS X) (v : SampleCS X n → Fin n → ℝ)
    (t : Fin n) (a : ℝ) (z : SampleCS X n) (x : X) : Set ℝ :=
  {y | let u := Function.update z t (x, y)
       leQuantCS (normCS (v u)) (scoresCS S u) t a (scoresCS S u t)}

noncomputable def tailCS {n : ℕ} (p r : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if r j < r i then p j else 0

def acceptsCS {X : Type} {n : ℕ} (S : ScoreCS X) (v : SampleCS X n → Fin n → ℝ)
    (t : Fin n) (a : ℝ) : Set (SampleCS X n) :=
  {z | tailCS (normCS (v z)) (scoresCS S z) t < a}


-- Changing a single marginal of a product measure changes the density
-- by just the likelihood ratio evaluated at that coordinate.
theorem tiltPiCS {Z : Type} [MeasurableSpace Z] {n : ℕ} (t : Fin n)
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (d : Z → ℝ≥0∞) (hd : Measurable d) (hPQ : P.withDensity d = Q) :
    Measure.pi (fun i => if i = t then Q else P) =
      (Measure.pi (fun _ : Fin n => P)).withDensity (fun z => d (z t)) := by
  let L := fun i : Fin n => if i = t then Q else P
  have hL (i : Fin n) : IsProbabilityMeasure (L i) := by unfold L; split <;> infer_instance
  change Measure.pi L = _
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), Measure.restrict_pi_pi]
  let R := fun i : Fin n => P.restrict (s i)
  change (∫⁻ z, d (Function.eval t z) ∂Measure.pi R) = _
  rw [← lintegral_map hd (measurable_pi_apply t), Measure.pi_map_eval,
      lintegral_smul_measure, smul_eq_mul,
      ← Finset.prod_erase_mul _ (fun i => L i (s i)) (Finset.mem_univ t)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [R, L, Finset.ne_of_mem_erase hi]
  · simp only [L, ite_true, ← hPQ, withDensity_apply _ (hs t), R]

theorem permIidCS {Z : Type} [MeasurableSpace Z] {n : ℕ} (P : Measure Z)
    [IsProbabilityMeasure P] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z : Fin n → Z => z ∘ σ) (Measure.pi fun _ => P)
      (Measure.pi fun _ => P) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => P) σ.symm
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => Z) σ.symm) =
      (fun z : Fin n → Z => z ∘ σ) := by
    funext z i
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Z) σ.symm z (σ i)
  rw [← he]
  exact h

noncomputable def lawCS {X : Type} [MeasurableSpace X] {n : ℕ} (t : Fin n)
    (P Q : Measure X) (K : Kernel X ℝ) : Measure (SampleCS X n) :=
  Measure.pi (fun i => if i = t then Q ⊗ₘ K else P ⊗ₘ K)

instance lawCS_prob {X : Type} [MeasurableSpace X] {n : ℕ} (t : Fin n)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel X ℝ) [IsMarkovKernel K] : IsProbabilityMeasure (lawCS t P Q K) := by
  have hi (i : Fin n) : IsProbabilityMeasure (if i = t then Q ⊗ₘ K else P ⊗ₘ K) := by
    split <;> infer_instance
  unfold lawCS
  infer_instance

theorem tiltLawCS {X : Type} [MeasurableSpace X] {n : ℕ} (t : Fin n)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel X ℝ) [IsMarkovKernel K] (w : X → ℝ) (hw : Measurable w)
    (hPQ : P.withDensity (fun x => ENNReal.ofReal (w x)) = Q) :
    lawCS t P Q K = (Measure.pi (fun _ : Fin n => P ⊗ₘ K)).withDensity
      (fun z => ENNReal.ofReal (rawCS w z t)) := by
  refine tiltPiCS t (P ⊗ₘ K) (Q ⊗ₘ K) (fun z => ENNReal.ofReal (w z.1))
    (hw.ennreal_ofReal.comp measurable_fst) ?_
  rw [← hPQ, Measure.withDensity_compProd hw.ennreal_ofReal]


theorem scoresPermCS {X : Type} {n : ℕ} (S : ScoreCS X) (z : SampleCS X n)
    (σ : Equiv.Perm (Fin n)) : scoresCS S (z ∘ σ) = scoresCS S z ∘ σ := by
  funext i
  have h : ((Finset.univ.erase i).val.map (z ∘ σ)) =
      ((Finset.univ.erase (σ i)).val.map z) := by
    have he : (Finset.univ.erase i).map σ.toEmbedding = Finset.univ.erase (σ i) := by
      rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
    rw [← he, Finset.map_val, Multiset.map_map]
    rfl
  exact congrArg (S (z (σ i))) h

theorem quantCS {n : ℕ} (p r : Fin n → ℝ) (i : Fin n) (a : ℝ)
    (hp : ∀ j, 0 ≤ p j) (ha : 0 < a) :
    leQuantCS p r i a (r i) ↔ tailCS p r i < a := by
  let T := Finset.univ.filter (fun j => r j < r i)
  let U := Finset.univ.erase i
  unfold leQuantCS tailCS
  simp only [← Finset.sum_filter]
  change (∀ q : ℝ, a ≤ ∑ j ∈ U.filter (fun j => r j ≤ q), p j → r i ≤ q) ↔
    (∑ j ∈ T, p j) < a
  constructor
  · intro hh
    by_contra! hc
    have hn : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hc
      exact ha.not_ge hc
    obtain ⟨k, hk, hm⟩ := Finset.exists_max_image T r hn
    have hsub : T ⊆ U.filter (fun j => r j ≤ r k) := by
      intro j hj
      have hl : r j < r i := (Finset.mem_filter.mp hj).2
      have hne : j ≠ i := fun he => hl.ne (congrArg r he)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, mem_univ _⟩, hm j hj⟩
    have hl : r k < r i := (Finset.mem_filter.mp hk).2
    exact hl.not_ge (hh (r k) (hc.trans (Finset.sum_le_sum_of_subset_of_nonneg
      hsub (fun j _ _ => hp j))))
  · intro h q hq
    by_contra! hl
    have hsub : U.filter (fun j => r j ≤ q) ⊆ T := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hj).2).trans_lt hl⟩
    exact h.not_ge (hq.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hp j)))

theorem normNonnegCS {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin n) :
    0 ≤ normCS v i := div_nonneg (hv i) (Finset.sum_nonneg (fun j _ => hv j))

theorem coverCS {X : Type} {n : ℕ} (S : ScoreCS X) (v : SampleCS X n → Fin n → ℝ)
    (t : Fin n) (a : ℝ) (hv : ∀ z i, 0 ≤ v z i) (ha : 0 < a) :
    {z : SampleCS X n | (z t).2 ∈ bandCS S v t a z (z t).1} = acceptsCS S v t a := by
  ext z
  have hu : Function.update z t ((z t).1, (z t).2) = z := Function.update_eq_self t z
  simp only [bandCS, Set.mem_ofPred_eq, hu, acceptsCS]
  exact quantCS _ _ _ _ (normNonnegCS (hv z)) ha

theorem measurableAcceptsCS {X : Type} [MeasurableSpace X] {n : ℕ} (S : ScoreCS X)
    (v : SampleCS X n → Fin n → ℝ) (t : Fin n) (a : ℝ)
    (hS : Measurable (scoresCS S (n := n))) (hv : ∀ i, Measurable fun z => v z i) :
    MeasurableSet (acceptsCS S v t a) := by
  have hm (i : Fin n) : Measurable (fun z : SampleCS X n => scoresCS S z i) :=
    (measurable_pi_apply i).comp hS
  have hd : Measurable (fun z => ∑ j, v z j) := Finset.measurable_fun_sum _ (fun i _ => hv i)
  unfold acceptsCS tailCS normCS
  exact measurableSet_lt (Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt (hm i) (hm t)) ((hv i).div hd) measurable_const)
      measurable_const

theorem tailPermCS {n : ℕ} (v r : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    tailCS (normCS (v ∘ σ)) (r ∘ σ) i = tailCS (normCS v) r (σ i) := by
  unfold tailCS normCS
  simp only [Function.comp_apply, Equiv.sum_comp σ v]
  exact Equiv.sum_comp σ (fun j => if r j < r (σ i) then v j / ∑ k, v k else 0)

-- Choose a failing index with smallest score. Every score strictly below
-- it passes, even if some scores coincide or some weights are zero.
theorem rankCS {n : ℕ} (v r : Fin n → ℝ) (a : ℝ) (hv : ∀ i, 0 ≤ v i) (ha : a ≤ 1) :
    a * (∑ i, v i) ≤ ∑ i, if tailCS (normCS v) r i < a then v i else 0 := by
  let bad := Finset.univ.filter (fun i => ¬ tailCS (normCS v) r i < a)
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => hv i)
  by_cases hb : bad.Nonempty
  · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image bad r hb
    have hfail : a ≤ tailCS (normCS v) r k := le_of_not_gt (Finset.mem_filter.mp hk).2
    have he : tailCS (normCS v) r k = tailCS v r k / ∑ i, v i := by
      simp only [tailCS, normCS, Finset.sum_div, ite_div, zero_div]
    rw [he] at hfail
    calc
      _ ≤ tailCS v r k := by
        rcases hsum.eq_or_lt with h0 | hp
        · rw [← h0, mul_zero]
          refine Finset.sum_nonneg fun j _ => ?_
          split
          · exact hv j
          · exact le_rfl
        · exact (le_div_iff₀ hp).mp hfail
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : tailCS (normCS v) r i < a
        · rw [ite_eq_left hi]
          split
          · exact le_rfl
          · exact hv i
        · have hki := hmin i (Finset.mem_filter.mpr ⟨mem_univ _, hi⟩)
          rw [ite_eq_right (not_lt_of_ge hki), ite_eq_right hi]
  · have hall (i) : tailCS (normCS v) r i < a := by
      by_contra hi
      exact hb ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    simp only [ite_eq_left (hall _)]
    exact mul_le_of_le_one_left hsum ha


theorem orbitCS {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    (F : I → Ω → Ω) (hF : ∀ i, MeasurePreserving (F i) μ μ)
    (g : Ω → ℝ) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) :
    (∫⁻ z, ENNReal.ofReal (∑ i, g (F i z)) ∂μ) =
      (Fintype.card I : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal (g z) ∂μ) := by
  let G := fun i z => ENNReal.ofReal (g (F i z))
  have hm (i) : Measurable (G i) := hg.ennreal_ofReal.comp (hF i).measurable
  have he (i) : (∫⁻ z, G i z ∂μ) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
    unfold G
    rw [← lintegral_map hg.ennreal_ofReal (hF i).measurable, (hF i).map_eq]
  calc
    _ = ∫⁻ z, ∑ i, G i z ∂μ :=
      lintegral_congr fun z => ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 (F i z))
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => hm i)]
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

-- Sum the change-of-measure identity over measure-preserving reindexings.
-- Nonnegative integrals avoid boundedness assumptions on the likelihood ratio.
theorem averageCS {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ ν : Measure Ω) [IsProbabilityMeasure ν] (d : Ω → ℝ)
    (hm : Measurable d) (hd : ∀ z, 0 ≤ d z)
    (he : ν = μ.withDensity (fun z => ENNReal.ofReal (d z)))
    (E : Set Ω) (hE : MeasurableSet E) (F : I → Ω → Ω)
    (hF : ∀ i, MeasurePreserving (F i) μ μ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ z, a * (∑ i, d (F i z)) ≤ ∑ i, E.indicator d (F i z)) :
    a ≤ ν.real E := by
  have hν : (∫⁻ z, ENNReal.ofReal (d z) ∂μ) = 1 := by
    have h1 : ν Set.univ = 1 := measure_univ
    rwa [he, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hνE : (∫⁻ z, ENNReal.ofReal (E.indicator d z) ∂μ) = ν E := by
    rw [he, withDensity_apply _ hE, ← lintegral_indicator hE]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ E <;> simp [hz]
  have hg0 (z) : 0 ≤ E.indicator d z := by
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]; exact hd z
    · rw [Set.indicator_of_notMem hz]
  have hs : Measurable (fun z => ∑ i, d (F i z)) :=
    Finset.measurable_fun_sum _ (fun i _ => hm.comp (hF i).measurable)
  have hc : (Fintype.card I : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν E)).mp
  apply (ENNReal.mul_le_mul_iff_right hc (ENNReal.natCast_ne_top _)).mp
  calc
    _ = ENNReal.ofReal a * (∫⁻ z, ENNReal.ofReal (∑ i, d (F i z)) ∂μ) := by
      rw [orbitCS μ F hF d hm hd, hν, mul_one, mul_comm]
    _ ≤ ∫⁻ z, ENNReal.ofReal (∑ i, E.indicator d (F i z)) ∂μ := by
      rw [← lintegral_const_mul _ hs.ennreal_ofReal]
      exact lintegral_mono fun z => by
        rw [← ENNReal.ofReal_mul ha]
        exact ENNReal.ofReal_le_ofReal (h z)
    _ = _ := by rw [orbitCS μ F hF _ (hm.indicator hE) hg0, hνE]


theorem averageOuterCS {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ ν : Measure Ω) [IsProbabilityMeasure ν] (d : Ω → ℝ)
    (hm : Measurable d) (hd : ∀ z, 0 ≤ d z)
    (he : ν = μ.withDensity (fun z => ENNReal.ofReal (d z)))
    (E : Set Ω) (F : I → Ω → Ω)
    (hF : ∀ i, MeasurePreserving (F i) μ μ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ z, a * (∑ i, d (F i z)) ≤ ∑ i, E.indicator d (F i z)) :
    a ≤ ν.real E := by
  have hG := measurableSet_toMeasurable ν E
  have inc := subset_toMeasurable ν E
  have r : ν.real (toMeasurable ν E) = ν.real E := by
    simp only [Measure.real, measure_toMeasurable]
  rw [← r]
  refine averageCS μ ν d hm hd he (toMeasurable ν E) hG F hF a ha ?_
  intro z
  apply (h z).trans
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : F i z ∈ E
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (inc hx)]
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun y _ => hd y) _

theorem acceptsPermCS {X : Type} {n : ℕ} (S : ScoreCS X)
    (v : SampleCS X n → Fin n → ℝ) (t : Fin n) (a : ℝ) (z : SampleCS X n)
    (σ : Equiv.Perm (Fin n)) (hv : v (z ∘ σ) = v z ∘ σ) :
    z ∘ σ ∈ acceptsCS S v t a ↔ tailCS (normCS (v z)) (scoresCS S z) (σ t) < a := by
  change tailCS (normCS (v (z ∘ σ))) (scoresCS S (z ∘ σ)) t < a ↔ _
  rw [hv, scoresPermCS, tailPermCS]

theorem measurableRawCS {X : Type} [MeasurableSpace X] {n : ℕ}
    {w : X → ℝ} (hw : Measurable w) (i : Fin n) :
    Measurable (fun z : SampleCS X n => rawCS w z i) :=
  hw.comp (measurable_pi_apply i).fst

theorem normalizedCS {X : Type} [MeasurableSpace X] {n : ℕ} (t : Fin n)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel X ℝ) [IsMarkovKernel K] (w : X → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hPQ : P.withDensity (fun x => ENNReal.ofReal (w x)) = Q) :
    ∀ᵐ z ∂lawCS t P Q K, 0 < ∑ i, rawCS w z i ∧ (∑ i, normCS (rawCS w z) i) = 1 := by
  rw [tiltLawCS t P Q K w hw hPQ, ae_withDensity_iff (measurableRawCS hw t).ennreal_ofReal]
  refine Filter.Eventually.of_forall fun z hz => ?_
  have hpos : 0 < ∑ i, rawCS w z i := (ENNReal.ofReal_ne_zero_iff.mp hz).trans_le
    (Finset.single_le_sum (f := rawCS w z) (fun i _ => hw0 _) (Finset.mem_univ t))
  refine ⟨hpos, ?_⟩
  unfold normCS
  rw [← Finset.sum_div, div_self hpos.ne']

-- Every nonnegative measurable version of the likelihood ratio works.
theorem shiftCoverageCS {X : Type} [MeasurableSpace X] {n : ℕ} (t : Fin n)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel X ℝ) [IsMarkovKernel K] (w : X → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hPQ : P.withDensity (fun x => ENNReal.ofReal (w x)) = Q)
    (S : ScoreCS X) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    a ≤ (lawCS t P Q K).real {z | (z t).2 ∈ bandCS S (rawCS w) t a z (z t).1} := by
  have hn : Nonempty (Fin n) := ⟨t⟩
  let d := fun z : SampleCS X n => rawCS w z t
  let E := acceptsCS S (rawCS w) t a
  let F := fun i (z : SampleCS X n) => z ∘ Equiv.swap i t
  have hv (z : SampleCS X n) (i) : 0 ≤ rawCS w z i := hw0 _
  rw [coverCS S _ t a hv ha]
  refine averageOuterCS _ _ d (measurableRawCS hw t) (fun z => hv z t) (tiltLawCS t P Q K w hw hPQ)
    E F
    (fun i => permIidCS _ (Equiv.swap i t)) a ha.le ?_
  intro z
  have hd (i) : d (F i z) = rawCS w z i := by simp [d, F, rawCS]
  simp only [hd]
  refine (rankCS (rawCS w z) (scoresCS S z) a (hv z) ha').trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : F i z ∈ E ↔ tailCS (normCS (rawCS w z)) (scoresCS S z) i < a := by
    simpa only [Equiv.swap_apply_right] using
      acceptsPermCS S (rawCS w) t a z (Equiv.swap i t) rfl
  by_cases hi : F i z ∈ E
  · rw [Set.indicator_of_mem hi, hd, ite_eq_left (he.mp hi)]
  · rw [Set.indicator_of_notMem hi, ite_eq_right (mt he.mpr hi)]

-- [REPAIR] SAFE_GENERALIZATION L452-464. No measurability restriction on scores.
-- For every coverage event with a probability, including completion-measurable
-- events, Measure.real is that probability. For arbitrary sets the same bound
-- holds for outer measure by passing to a measurable hull of equal measure.
-- [REPAIR] IMPLICIT_GUARD L426-427, L451-452. The RN derivative is set to zero
-- where infinite, a P-null and hence Q-null set.
-- [REPAIR] IMPLICIT_GUARD L437-442, L456-459. If the total weight vanishes,
-- all finite scores pass. By normalizedCS this case has probability zero.
-- Corollary 1. Fin d → ℝ has its canonical finite product Borel structure.
-- Positions 0,...,n-1 are training observations. Position n is the test pair.
def claim_1 : Prop :=
  ∀ (d n : ℕ)
    (P Q : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel (Fin d → ℝ) ℝ) [IsMarkovKernel K], Q ≪ P →
    ∀ (S : ScoreCS (Fin d → ℝ)),
    ∀ α : ℝ, 0 < α → α < 1 →
    let t := Fin.last n
    let w := fun x => (Q.rnDeriv P x).toReal
    1 - α ≤ (lawCS t P Q K).real {z | (z t).2 ∈ bandCS S (rawCS w) t (1 - α) z (z t).1}

theorem prove_claim_1 : claim_1 := by
  intro d n P Q _ _ K _ hPQ S α hα hα'
  let w := fun x => (Q.rnDeriv P x).toReal
  have recover (X : Type) [MeasurableSpace X] (R T : Measure X)
      [IsProbabilityMeasure R] [IsProbabilityMeasure T] (ac : T ≪ R) :
      R.withDensity (fun x => ENNReal.ofReal (T.rnDeriv R x).toReal) = T := by
    refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq T R ac)
    exact (Measure.rnDeriv_ne_top T R).mono fun x hx => ENNReal.ofReal_toReal hx
  have he : P.withDensity (fun x => ENNReal.ofReal (w x)) = Q := recover _ P Q hPQ
  exact shiftCoverageCS (Fin.last n) P Q K w (Measure.measurable_rnDeriv Q P).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) he S _ (sub_pos.mpr hα') (sub_le_self _ hα.le)

end Audit.A11449
