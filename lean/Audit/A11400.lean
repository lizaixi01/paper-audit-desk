import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11400

open MeasureTheory Filter
open scoped ENNReal

def waPlan {X : Type*} [MeasurableSpace X] (ν : Measure X) (ψ : X → ℝ)
    (c : X × X → ℝ) (γ : Measure (X × X)) : Prop :=
  γ.map Prod.snd = ν ∧ Integrable ψ (γ.map Prod.fst) ∧ Integrable c γ

def waA {X : Type*} [MeasurableSpace X] (ν : Measure X) (ψ : X → ℝ)
    (c : X × X → ℝ) (x y : ℝ) : Prop :=
  ∃ γ : Measure (X × X), waPlan ν ψ c γ ∧
    (∫ q, c q ∂γ) = x ∧ (∫ a, ψ a ∂γ.map Prod.fst) = y

def waRealize {X : Type*} [MeasurableSpace X] (ν : Measure X) (ψ : X → ℝ)
    (c : X × X → ℝ) (l : ℝ) (F : X → ℝ) : Prop :=
  Integrable F ν ∧ ∃ γ : Measure (X × X), waPlan ν ψ c γ ∧
    ∀ᵐ q ∂γ, ψ q.1 - l * c q = F q.2

noncomputable def waNext {X : Type*} (ψ : X → ℝ) (c : X × X → ℝ)
    (l : ℝ) (F : X → ℝ) (x : X) (k : ℕ) (z : X) : ℝ :=
  if c (x,z) ≤ (k : ℝ) then max (F z) (ψ x - l * c (x,z)) else F z

-- The finite value of the pointwise infimum is specified by its lower bounds.
-- At points where the infimum is -∞ there is no real representative.
def waPhi {X : Type*} [MeasurableSpace X] (ν : Measure X) (ψ : X → ℝ)
    (c : X × X → ℝ) (l : ℝ) (φ : X → ℝ) : Prop :=
  Integrable φ ν ∧ ∀ᵐ z ∂ν, IsGLB (Set.range (fun x => l * c (x,z) - ψ x)) (φ z)

-- L901–914. The diagonal gives Φ ≤ -ψ, so the integral of Φ is > -∞
-- precisely when Φ has an integrable real representative. Empty infimum = ∞.
noncomputable def waKappa {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (ψ : X → ℝ) (c : X × X → ℝ) : ℝ≥0∞ :=
  sInf {r | ∃ l : ℝ, 0 ≤ l ∧ r = ENNReal.ofReal l ∧ ∃ φ, waPhi ν ψ c l φ}

def waPrimal {X : Type*} [MeasurableSpace X] (ν : Measure X) (ψ : X → ℝ)
    (c : X × X → ℝ) (b : ℝ) : Set ℝ :=
  {y | ∃ x, waA ν ψ c x y ∧ x ≤ b}

def waDual {X : Type*} [MeasurableSpace X] (ν : Measure X) (ψ : X → ℝ)
    (c : X × X → ℝ) (b : ℝ) : Set ℝ :=
  {d | ∃ (l : ℝ) (φ : X → ℝ), 0 ≤ l ∧ waPhi ν ψ c l φ ∧ l * b - (∫ z, φ z ∂ν) = d}

lemma waRealizeBound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ψ : X → ℝ} {c : X × X → ℝ} {l : ℝ} {F : X → ℝ} {B : ℝ}
    (h : waRealize ν ψ c l F) (ht : ∀ x y, waA ν ψ c x y → y - l*x ≤ B) :
    (∫ z, F z ∂ν) ≤ B := by
  obtain ⟨hi, γ, ⟨hm, hp, hc⟩, he⟩ := h
  have hh := ht _ _ ⟨γ, ⟨hm, hp, hc⟩, rfl, rfl⟩
  have hi1 : Integrable (fun q : X × X => ψ q.1) γ := hp.comp_measurable measurable_fst
  rw [← hm] at hi ⊢
  rw [integral_map measurable_snd.aemeasurable hi.aestronglyMeasurable,
    ← integral_congr_ae he, integral_sub hi1 (hc.const_mul l),
    integral_const_mul]
  rw [integral_map measurable_fst.aemeasurable hp.aestronglyMeasurable] at hh
  exact hh

lemma waUpper {X : Type*} [MeasurableSpace X] {ν : Measure X} {ψ : X → ℝ}
    {c : X × X → ℝ} {l : ℝ} {φ : X → ℝ} (h : waPhi ν ψ c l φ) :
    ∀ᵐ z ∂ν, ∀ x, ψ x - l*c (x,z) ≤ -φ z := by
  filter_upwards [h.2] with z hz
  intro x
  have hh : φ z ≤ l*c (x,z) - ψ x := hz.1 ⟨x, rfl⟩
  linarith only [hh]

-- Even for a merely measurable primal payoff, a finite dual term controls
-- its positive part. A defined infinite primal expectation can only be -∞.
lemma waPosPart {X : Type*} [MeasurableSpace X] {ν : Measure X} {ψ : X → ℝ}
    {c : X × X → ℝ} {γ : Measure (X × X)} (hm : γ.map Prod.snd = ν)
    (hc : Integrable c γ) (hp : AEMeasurable ψ (γ.map Prod.fst))
    (hk : waKappa ν ψ c < ∞) :
    Integrable (fun x => max (ψ x) 0) (γ.map Prod.fst) := by
  obtain ⟨_, ⟨l, _, _, φ, hφ⟩, _⟩ := sInf_lt_iff.mp hk
  have hu := waUpper hφ
  have hi := hφ.1
  rw [← hm] at hi hu
  have ha : AEStronglyMeasurable (fun x => max (ψ x) 0) (γ.map Prod.fst) :=
    (hp.max aemeasurable_const).aestronglyMeasurable
  apply (integrable_map_measure ha measurable_fst.aemeasurable).mpr
  refine (((hc.const_mul l).sub (hi.comp_measurable measurable_snd)).norm).mono'
    (ha.comp_aemeasurable measurable_fst.aemeasurable) ?_
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hu] with q hq
  change ‖max (ψ q.1) 0‖ ≤ ‖l * c q - φ q.2‖
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  apply max_le _ (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  have hb : ψ q.1 - l * c q ≤ -φ q.2 := hq q.1
  linarith only [hb]

lemma waSlope (A : ℝ → ℝ → Prop) (b v : ℝ) (hb : 0 < b) (h0 : ∃ y, A 0 y)
    (hmix : ∀ x y z w t : ℝ, A x y → A z w → 0 ≤ t → t ≤ 1 →
      A (t*x+(1-t)*z) (t*y+(1-t)*w))
    (hv : ∀ x y, A x y → x ≤ b → y ≤ v) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ x y, A x y → y - l*x ≤ v - l*b := by
  let S : Set ℝ := {s | s = 0 ∨ ∃ z w, A z w ∧ b < z ∧ s = (w-v)/(z-b)}
  have hzero : (0 : ℝ) ∈ S := Or.inl rfl
  -- Mixing across the budget bounds each right slope by each left slope.
  have hleft (x y : ℝ) (ha : A x y) (hx : x < b) : (v-y)/(b-x) ∈ upperBounds S := by
    intro s hs
    rcases hs with rfl | ⟨z, w, haz, hz, rfl⟩
    · exact div_nonneg (sub_nonneg.mpr (hv x y ha hx.le)) (sub_nonneg.mpr hx.le)
    have hd : 0 < z-x := sub_pos.mpr (hx.trans hz)
    let t := (b-x)/(z-x)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.le) hd.le
    have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith only [hz])
    have he : t*(z-x) = b-x := div_mul_cancel₀ _ hd.ne'
    have he' : t*z+(1-t)*x = b := by linarith only [he]
    have hm := hmix z w x y t haz ha ht ht'
    rw [he'] at hm
    have hprod := mul_le_mul_of_nonneg_right (hv b _ hm le_rfl) hd.le
    rw [div_le_div_iff₀ (sub_pos.mpr hz) (sub_pos.mpr hx)]
    linarith only [hprod, congrArg (fun r : ℝ => r * w) he, congrArg (fun r : ℝ => r * y) he]
  obtain ⟨y₀, hA⟩ := h0
  have hbd : BddAbove S := ⟨_, hleft 0 y₀ hA hb⟩
  refine ⟨sSup S, le_csSup hbd hzero, ?_⟩
  intro x y ha
  rcases lt_trichotomy x b with hx | rfl | hx
  · have hh := (le_div_iff₀ (sub_pos.mpr hx)).mp (csSup_le ⟨0, hzero⟩ (hleft x y ha hx))
    linarith only [hh]
  · linarith only [hv _ _ ha le_rfl]
  · have hmem : (y-v)/(x-b) ∈ S := Or.inr ⟨x, y, ha, hx, rfl⟩
    have hh := (div_le_iff₀ (sub_pos.mpr hx)).mp (le_csSup hbd hmem)
    linarith only [hh]

open MeasureTheory
open scoped ENNReal

lemma waMono {X : Type*} [MeasurableSpace X] {ν : Measure X} (F : ℕ → X → ℝ) (v : ℝ)
    (hi : ∀ n, Integrable (F n) ν) (hm : ∀ n z, F n z ≤ F (n+1) z)
    (hb : ∀ n, (∫ z, F n z ∂ν) ≤ v) :
    ∃ f : X → ℝ, Integrable f ν ∧ (∫ z, f z ∂ν) ≤ v ∧
      ∀ᵐ z ∂ν, IsLUB (Set.range (fun n => F n z)) (f z) := by
  let G : ℕ → X → ℝ≥0∞ := fun n z => ENNReal.ofReal (F n z - F 0 z)
  let H : X → ℝ≥0∞ := fun z => ⨆ n, G n z
  have mf (z : X) : Monotone (fun n => F n z) :=
    monotone_nat_of_le_succ (fun n => hm n z)
  have hpos (n : ℕ) (z : X) : 0 ≤ F n z - F 0 z :=
    sub_nonneg.mpr (mf z (Nat.zero_le n))
  have mg (n : ℕ) : AEMeasurable (G n) ν :=
    ((hi n).aemeasurable.sub (hi 0).aemeasurable).ennreal_ofReal
  have mh : AEMeasurable H ν := AEMeasurable.iSup mg
  have hbound : (∫⁻ z, H z ∂ν) ≤ ENNReal.ofReal (v - ∫ z, F 0 z ∂ν) := by
    have hmono : ∀ᵐ z ∂ν, Monotone (fun n => G n z) :=
      ae_of_all _ fun z _ _ h => ENNReal.ofReal_le_ofReal (sub_le_sub (mf z h) le_rfl)
    unfold H
    rw [lintegral_iSup' mg hmono]
    refine iSup_le fun n => ?_
    have his : Integrable (fun z => F n z - F 0 z) ν := (hi n).sub (hi 0)
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal his (ae_of_all _ (hpos n)), integral_sub (hi n) (hi 0)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hb n])
  have hfin : (∫⁻ z, H z ∂ν) ≠ ∞ := (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  have htop := ae_lt_top' mh hfin
  have hir := integrable_toReal_of_lintegral_ne_top mh hfin
  refine ⟨fun z => (H z).toReal + F 0 z, hir.add (hi 0), ?_, ?_⟩
  · rw [integral_add hir (hi 0), integral_toReal mh htop]
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hb 0))] at ht
    linarith only [ht]
  · filter_upwards [htop] with z hz
    constructor
    · rintro _ ⟨n, rfl⟩
      have hle : ENNReal.ofReal (F n z - F 0 z) ≤ H z := le_iSup (fun i => G i z) n
      have ht := ENNReal.toReal_mono hz.ne hle
      rw [ENNReal.toReal_ofReal (hpos n z)] at ht
      exact sub_le_iff_le_add.mp ht
    · intro b h
      have hb0 : F 0 z ≤ b := h (Set.mem_range_self 0)
      have hle : H z ≤ ENNReal.ofReal (b - F 0 z) := by
        refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
        have hn : F n z ≤ b := h (Set.mem_range_self n)
        linarith only [hn]
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hb0)] at ht
      exact le_sub_iff_add_le.mp ht

open TopologicalSpace

-- Use the pointwise graph as a subspace. No regularity of ψ in the first variable is needed.
lemma waDense {X : Type*} [MetricSpace X] [SecondCountableTopology X] [Nonempty X]
    (ψ : X → ℝ) (c : X × X → ℝ) (hc : Continuous c) (l : ℝ) :
    ∃ a : ℕ → X × ℕ, ∀ z : X, ∀ b : ℝ,
      (∀ n, c ((a n).1,z) ≤ ((a n).2 : ℝ) → ψ (a n).1 - l*c ((a n).1,z) ≤ b) →
      ∀ x, ψ x - l*c (x,z) ≤ b := by
  let G := {q : X × ℝ // ψ q.1 = q.2}
  let x₀ : X := Classical.arbitrary X
  have : Nonempty G := ⟨⟨(x₀, ψ x₀), rfl⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq G
  refine ⟨fun n => ((u (Nat.unpair n).1).val.1, (Nat.unpair n).2), ?_⟩
  intro z b h x
  refine hu.induction_on (p := fun q : G => q.val.2 - l*c (q.val.1,z) ≤ b)
    ⟨(x, ψ x), rfl⟩ ?_ ?_
  · have hval : Continuous (fun q : G => q.val) := continuous_subtype_val
    have hcz : Continuous (fun q : G => c (q.val.1,z)) :=
      hc.comp (hval.fst.prodMk continuous_const)
    exact isClosed_le (hval.snd.sub (continuous_const.mul hcz)) continuous_const
  · intro i
    obtain ⟨k, hk⟩ := exists_nat_ge (c ((u i).val.1,z))
    have hi := h (Nat.pair i k)
    simp only [Nat.unpair_pair] at hi
    rw [← (u i).property]
    exact hi hk

lemma waDiag {X : Type*} [MeasurableSpace X] {ν : Measure X} {ψ : X → ℝ} {c : X × X → ℝ}
    [MeasurableEq X] (hψ : Integrable ψ ν) (hc : ∀ z, c (z,z) = 0) (l : ℝ) :
    waRealize ν ψ c l ψ ∧ ∃ y, waA ν ψ c 0 y := by
  let D : X → X × X := fun z => (z,z)
  let γ := ν.map D
  have hm : Measurable D := measurable_id.prodMk measurable_id
  have h1 : γ.map Prod.fst = ν := (Measure.map_map measurable_fst hm).trans Measure.map_id
  have h2 : γ.map Prod.snd = ν := (Measure.map_map measurable_snd hm).trans Measure.map_id
  have hd : ∀ᵐ q ∂γ, q.1 = q.2 :=
    (ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).mpr
      (ae_of_all _ fun _ => rfl)
  have hz : c =ᵐ[γ] 0 := by
    filter_upwards [hd] with q hq
    exact (congrArg c (Prod.ext hq rfl : q = (q.2,q.2))).trans (hc q.2)
  have hp : waPlan ν ψ c γ :=
    ⟨h2, h1.symm ▸ hψ, (integrable_zero _ _ γ).congr hz.symm⟩
  refine ⟨⟨hψ, γ, hp, ?_⟩, ⟨_, γ, hp, integral_eq_zero_of_ae hz, rfl⟩⟩
  filter_upwards [hd, hz] with q hq hzero
  simp only [hq, hzero, Pi.zero_apply, mul_zero, sub_zero]

lemma waMix {X : Type*} [MeasurableSpace X] {ν : Measure X} {ψ : X → ℝ} {c : X × X → ℝ}
    (x y z w t : ℝ) (h : waA ν ψ c x y) (h' : waA ν ψ c z w)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : waA ν ψ c (t*x+(1-t)*z) (t*y+(1-t)*w) := by
  obtain ⟨γ, ⟨hγ, hi, hc⟩, hx, hy⟩ := h
  obtain ⟨δ, ⟨hδ, hj, hd⟩, hz, hw⟩ := h'
  let a := ENNReal.ofReal t
  let b := ENNReal.ofReal (1-t)
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hb : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hab : a + b = 1 := by
    dsimp [a,b]
    rw [← ENNReal.ofReal_add ht hu, add_sub_cancel, ENNReal.ofReal_one]
  have hat : a.toReal = t := ENNReal.toReal_ofReal ht
  have hbt : b.toReal = 1-t := ENNReal.toReal_ofReal hu
  have hm : (a • γ + b • δ).map Prod.fst = a • γ.map Prod.fst + b • δ.map Prod.fst := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable]
  refine ⟨a • γ + b • δ, ⟨?_, ?_, (hc.smul_measure ha).add_measure (hd.smul_measure hb)⟩, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable, hγ, hδ, ← add_smul, hab, one_smul]
  · rw [hm]
    exact (hi.smul_measure ha).add_measure (hj.smul_measure hb)
  · rw [integral_add_measure (hc.smul_measure ha) (hd.smul_measure hb),
      integral_smul_measure, integral_smul_measure, hat, hbt, hx, hz, smul_eq_mul, smul_eq_mul]
  · rw [hm, integral_add_measure (hi.smul_measure ha) (hj.smul_measure hb),
      integral_smul_measure, integral_smul_measure, hat, hbt, hy, hw, smul_eq_mul, smul_eq_mul]

lemma waWeak {X : Type*} [MeasurableSpace X] {ν : Measure X} {ψ : X → ℝ} {c : X × X → ℝ}
    {l x y : ℝ} {f : X → ℝ} (h : waA ν ψ c x y) (hi : Integrable f ν)
    (hu : ∀ᵐ z ∂ν, ∀ a, ψ a - l*c (a,z) ≤ f z) : y-l*x ≤ ∫ z, f z ∂ν := by
  obtain ⟨γ, ⟨hγ, hψ, hc⟩, hx, hy⟩ := h
  rw [← hγ] at hi hu ⊢
  have h1 : Integrable (fun q : X × X => ψ q.1) γ := hψ.comp_measurable measurable_fst
  have h2 : Integrable (fun q : X × X => f q.2) γ := hi.comp_measurable measurable_snd
  rw [← hy, ← hx, integral_map measurable_fst.aemeasurable hψ.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hi.aestronglyMeasurable,
      ← integral_const_mul, ← integral_sub h1 (hc.const_mul l)]
  refine integral_mono_ae (h1.sub (hc.const_mul l)) h2 ?_
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hu] with q hq
  exact hq q.1

lemma waStep {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {ν : Measure X} [IsProbabilityMeasure ν] {ψ : X → ℝ} {c : X × X → ℝ}
    {l : ℝ} {F : X → ℝ} (hc : Measurable c) (hn : ∀ q, 0 ≤ c q)
    (h : waRealize ν ψ c l F) (x : X) (k : ℕ) :
    waRealize ν ψ c l (waNext ψ c l F x k) := by
  obtain ⟨hf, γ, ⟨hm, hψ, hcost⟩, heq⟩ := h
  let f := hf.aemeasurable.mk F
  have hfm : Measurable f := hf.aemeasurable.measurable_mk
  have hfe : F =ᵐ[ν] f := hf.aemeasurable.ae_eq_mk
  let s : Set X := {z | c (x,z) ≤ (k : ℝ)} ∩ {z | f z ≤ ψ x - l * c (x,z)}
  have hcx : Measurable (fun z => c (x,z)) := hc.comp measurable_prodMk_left
  have hs : MeasurableSet s :=
    (measurableSet_le hcx measurable_const).inter
      (measurableSet_le hfm (measurable_const.sub (measurable_const.mul hcx)))
  have hnew : ∀ᵐ z ∂ν.restrict s, ψ x - l * c (x,z) = waNext ψ c l F x k z := by
    filter_upwards [ae_restrict_mem hs, hfe.restrict] with z hz hz'
    have hle : F z ≤ ψ x - l * c (x,z) := hz'.le.trans hz.2
    rw [waNext, ite_eq_left (show c (x,z) ≤ (k : ℝ) from hz.1), max_eq_right hle]
  have hold : ∀ᵐ z ∂ν.restrict sᶜ, F z = waNext ψ c l F x k z := by
    filter_upwards [ae_restrict_mem hs.compl, hfe.restrict] with z hz hz'
    unfold waNext
    by_cases hk : c (x,z) ≤ (k : ℝ)
    · have hgt : ¬ f z ≤ ψ x - l * c (x,z) := fun hle => hz ⟨hk, hle⟩
      rw [ite_eq_left hk, max_eq_left ((le_of_not_ge hgt).trans hz'.symm.le)]
    · rw [ite_eq_right hk]
  have hci : Integrable (fun z => c (x,z)) (ν.restrict s) := by
    refine (integrable_const (k : ℝ)).mono_nonneg hcx.aestronglyMeasurable
      (ae_of_all _ fun z => hn (x,z)) ?_
    filter_upwards [ae_restrict_mem hs] with z hz using hz.1
  have hemb : MeasurableEmbedding (Prod.mk x : X → X × X) :=
    measurableEmbedding_prodMk_left x
  have hr : (γ.restrict (Prod.snd ⁻¹' sᶜ)).map Prod.snd = ν.restrict sᶜ := by
    rw [← Measure.restrict_map measurable_snd hs.compl, hm]
  refine ⟨?_, (ν.restrict s).map (Prod.mk x) + γ.restrict (Prod.snd ⁻¹' sᶜ),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← Measure.restrict_add_restrict_compl hs (μ := ν)]
    exact (((integrable_const (ψ x)).sub (hci.const_mul l)).congr hnew).add_measure
      ((hf.mono_measure Measure.restrict_le_self).congr hold)
  · rw [Measure.map_add _ _ measurable_snd, hr, Measure.map_map measurable_snd hemb.measurable]
    change (ν.restrict s).map id + ν.restrict sᶜ = ν
    rw [Measure.map_id, Measure.restrict_add_restrict_compl hs]
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hemb.measurable]
    refine Integrable.add_measure ?_
      (hψ.mono_measure (Measure.map_mono Measure.restrict_le_self measurable_fst))
    change Integrable ψ ((ν.restrict s).map (fun _ => x))
    rw [Measure.map_const]
    exact (integrable_dirac (f := ψ) (a := x) (by simp)).smul_measure (measure_ne_top _ _)
  · exact Integrable.add_measure (hemb.integrable_map_iff.mpr hci)
      (hcost.mono_measure Measure.restrict_le_self)
  · apply ae_add_measure_iff.mpr
    refine ⟨hemb.ae_map_iff.mpr hnew, ?_⟩
    rw [← hr] at hold
    filter_upwards [ae_restrict_of_ae heq, ae_of_ae_map measurable_snd.aemeasurable hold]
      with q hq hq' using hq.trans hq'

open TopologicalSpace

-- Truncate the transport cost for each candidate and keep the best score
-- seen so far. Every finite stage is realized by an actual admissible plan.
noncomputable def waApprox {X : Type*} (ψ : X → ℝ) (c : X × X → ℝ)
    (l : ℝ) (a : ℕ → X × ℕ) : ℕ → X → ℝ
  | 0 => ψ
  | n+1 => waNext ψ c l (waApprox ψ c l a n) (a n).1 (a n).2

lemma waLimit {X : Type*} (ψ : X → ℝ) (c : X × X → ℝ) (l : ℝ)
    (a : ℕ → X × ℕ) (z : X)
    (hd : ∀ b : ℝ, (∀ n, c ((a n).1,z) ≤ ((a n).2 : ℝ) →
      ψ (a n).1 - l*c ((a n).1,z) ≤ b) → ∀ x, ψ x - l*c (x,z) ≤ b)
    (hz : c (z,z) = 0) {r : ℝ}
    (hr : IsLUB (Set.range (fun n => waApprox ψ c l a n z)) r) :
    IsGLB (Set.range (fun x => l*c (x,z) - ψ x)) (-r) := by
  constructor
  · rintro _ ⟨x, rfl⟩
    have hs : ψ x - l*c (x,z) ≤ r := by
      refine hd r (fun n hn => ?_) x
      have ht : waApprox ψ c l a (n+1) z ≤ r := hr.1 ⟨n+1, rfl⟩
      rw [waApprox, waNext, ite_eq_left hn] at ht
      exact (le_max_right _ _).trans ht
    linarith only [hs]
  · intro b hb
    have hu (x : X) : ψ x - l*c (x,z) ≤ -b := by
      have ht : b ≤ l*c (x,z) - ψ x := hb ⟨x, rfl⟩
      linarith only [ht]
    have hrb : r ≤ -b := by
      apply hr.2
      rintro _ ⟨n, rfl⟩
      change waApprox ψ c l a n z ≤ -b
      induction n with
      | zero => simpa only [waApprox, hz, mul_zero, sub_zero] using hu z
      | succ n ih =>
        rw [waApprox, waNext]
        split
        · exact max_le ih (hu _)
        · exact ih
    linarith only [hrb]

lemma waEnvelope {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {ψ : X → ℝ} {c : X × X → ℝ} {l B : ℝ}
    (hψ : Integrable ψ ν) (hc : Continuous c) (hn : ∀ q, 0 ≤ c q)
    (hz : ∀ z, c (z,z) = 0) (ht : ∀ x y, waA ν ψ c x y → y - l*x ≤ B) :
    ∃ φ, waPhi ν ψ c l φ ∧ -(∫ z, φ z ∂ν) ≤ B := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ν
  obtain ⟨a, ha⟩ := waDense ψ c hc l
  let F := waApprox ψ c l a
  have hF (n : ℕ) : waRealize ν ψ c l (F n) := by
    induction n with
    | zero => exact (waDiag hψ hz l).1
    | succ n ih => exact waStep hc.measurable hn ih (a n).1 (a n).2
  have hm (n : ℕ) (z : X) : F n z ≤ F (n+1) z := by
    change F n z ≤ waNext ψ c l (F n) (a n).1 (a n).2 z
    rw [waNext]
    split
    · exact le_max_left _ _
    · exact le_rfl
  obtain ⟨f, hi, hu, he⟩ := waMono F B (fun n => (hF n).1) hm
    (fun n => waRealizeBound (hF n) ht)
  refine ⟨fun z => -f z, ⟨hi.neg, ?_⟩, ?_⟩
  · filter_upwards [he] with z hz'
    exact waLimit ψ c l a z (ha z) (hz z) hz'
  · rwa [integral_neg, neg_neg]

lemma waWeakPair {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ψ : X → ℝ} {c : X × X → ℝ} {b y d : ℝ}
    (h : y ∈ waPrimal ν ψ c b) (hd : d ∈ waDual ν ψ c b) : y ≤ d := by
  obtain ⟨x, ha, hx⟩ := h
  obtain ⟨l, φ, hl, hφ, rfl⟩ := hd
  have hneg : Integrable (fun z => -φ z) ν := hφ.1.neg
  have hh := waWeak ha hneg (waUpper hφ)
  rw [integral_neg] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hx hl]

lemma waDuality {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {ψ : X → ℝ} {c : X × X → ℝ} {b : ℝ}
    (hψ : Integrable ψ ν) (hc : Continuous c) (hn : ∀ q, 0 ≤ c q)
    (hz : ∀ z, c (z,z) = 0) (hb : 0 < b) (hk : waKappa ν ψ c < ∞) :
    ∃ v : ℝ, IsLUB (waPrimal ν ψ c b) v ∧ IsGLB (waDual ν ψ c b) v := by
  have h0 := (waDiag hψ hz 0).2
  have hp : (waPrimal ν ψ c b).Nonempty := by
    obtain ⟨y, hy⟩ := h0
    exact ⟨y, 0, hy, hb.le⟩
  have hd : (waDual ν ψ c b).Nonempty := by
    obtain ⟨_, ⟨r, hr, _, φ, hφ⟩, _⟩ := sInf_lt_iff.mp hk
    exact ⟨_, r, φ, hr, hφ, rfl⟩
  have hbd : BddAbove (waPrimal ν ψ c b) := by
    obtain ⟨d, hd'⟩ := hd
    exact ⟨d, fun _ hy => waWeakPair hy hd'⟩
  let v := sSup (waPrimal ν ψ c b)
  have hv : IsLUB (waPrimal ν ψ c b) v := isLUB_csSup hp hbd
  obtain ⟨l, hl, ht⟩ := waSlope (waA ν ψ c) b v hb h0 waMix
    (fun x _ hy hx => hv.1 ⟨x, hy, hx⟩)
  obtain ⟨φ, hφ, hval⟩ := waEnvelope hψ hc hn hz ht
  refine ⟨v, hv, ?_, ?_⟩
  · intro d hd'
    exact hv.2 (fun _ hy => waWeakPair hy hd')
  · intro r hr
    have hh : r ≤ l*b - (∫ z, φ z ∂ν) := hr ⟨l, φ, hl, hφ, rfl⟩
    linarith only [hh, hval]

universe u

-- Theorem 1 (L1550–1554). The given metric is complete and separable (L740).
-- [REPAIR] L765 defines W_p first on finite-moment marginals. L816 extends
-- it to finite Borel measures. For all ν in L832–837 and L1552, use exactly
-- the coupling budget of L3530–3531, without a marginal moment restriction.
-- [REPAIR] L747, L797 and L832 assume integrability for ν only. The first
-- marginal need not measure ψ. Use its defined finite expectations, omitting
-- undefined terms. By waPosPart no defined +∞ is lost. A finite feasible
-- diagonal value and a finite dual term make -∞ and dual +∞ irrelevant.
def claim_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ), 1 ≤ p →
  ∀ (ν : Measure X) [IsProbabilityMeasure ν] (θ : ℝ), 0 < θ →
  ∀ (ψ : X → ℝ), Integrable ψ ν →
    let c := fun q : X × X => dist q.1 q.2 ^ p
    waKappa ν ψ c < ∞ →
    ∃ v : ℝ, IsLUB (waPrimal ν ψ c (θ ^ p)) v ∧ IsGLB (waDual ν ψ c (θ ^ p)) v

theorem prove_claim_1 : claim_1 := by
  intro X _ _ _ _ _ p hp ν _ θ hθ ψ hψ c hk
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hc : Continuous c :=
    (continuous_fst.dist continuous_snd).rpow_const (fun _ => Or.inr hp'.le)
  exact waDuality hψ hc (fun _ => Real.rpow_nonneg dist_nonneg _)
    (fun z => by simp only [c, dist_self, Real.zero_rpow hp'.ne'])
    (Real.rpow_pos_of_pos hθ p) hk

end Audit.A11400
