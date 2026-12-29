import Audit.A10234
import Audit.A10234s26
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10796

open Audit.A10234 Audit.A10234s26 MeasureTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {p q n : ℕ}
private noncomputable def mixLaw (μ : Measure Ω) (z : Ω) (e : ℝ) : Measure Ω :=
  ENNReal.ofReal (1-e) • μ + ENNReal.ofReal e • Measure.dirac z

private theorem mixProb (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω)
    {e : ℝ} (h : e ∈ Set.Ioo (0:ℝ) 1) : IsProbabilityMeasure (mixLaw μ z e) := by
  constructor
  simp only [mixLaw, add_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h.2.le) h.1.le, sub_add_cancel,
    ENNReal.ofReal_one]



private theorem mixInt [MeasurableSingletonClass Ω] {E : Type} [NormedAddCommGroup E] {μ : Measure Ω}
    {f : Ω → E} (hf : Integrable f μ) (z : Ω) (e : ℝ) :
    Integrable f (mixLaw μ z e) :=
  (hf.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (f:=f) (a:=z) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

private theorem mixFormula [MeasurableSingletonClass Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} {f : Ω → E} (hf : Integrable f μ) (z : Ω)
    {e : ℝ} (h : e ∈ Set.Ioo (0:ℝ) 1) :
    ∫ w, f w ∂mixLaw μ z e = (1-e) • (∫ w, f w ∂μ) + e • f z := by
  rw [mixLaw, integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (f:=f) (a:=z) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.2.le), ENNReal.toReal_ofReal h.1.le]

private theorem scaleDev [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Vec p} (hx : Measurable X) (z : Ω)
    {e : ℝ} (h : e ∈ Set.Ioo (0:ℝ) 1) (t : Vec p) :
    dev (mixLaw μ z e) X z t = (1-e)^2 * dev μ X z t := by
  have hf : Integrable (fun w => ph (X w) t) μ := by
    refine Integrable.of_bound (by unfold ph; fun_prop) 1 (ae_of_all _ fun w => ?_)
    simp [ph, Complex.norm_exp]
  have H : ph (X z) t - fc (mixLaw μ z e) X t =
      (1-e) • (ph (X z) t - fc μ X t) := by
    unfold fc
    rw [mixFormula hf z h]
    module
  rw [dev, H, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, dev]
  ring

private theorem atPoint {α : Type} [MeasurableSpace α] {μ : Measure α}
    {P : α → Prop} {z : α} (h : ∀ᵐ w ∂μ, P w) (hz : μ {z} ≠ 0) : P z := by
  by_contra hn
  exact hz (measure_mono_null (Set.singleton_subset_iff.mpr hn) (ae_iff.mp h))

private theorem takeLimit {a b d u v : ℝ}
    (hb : ∀ e ∈ Set.Ioo (0:ℝ) 1,
      (1-e)^2 * a ≤ (1-e)^2 * b ∧
      (1-e)^2 * b ≤ d * (u + ((1-e)*v + e*u))) :
    a ≤ b ∧ b ≤ d * (u + v) := by
  have tl (f : ℝ → ℝ) (hf : Continuous f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hf.continuousAt
  have ha := tl (fun e => (1-e)^2 * a) (by fun_prop)
  have ht := tl (fun e => (1-e)^2 * b) (by fun_prop)
  have hd := tl (fun e => d * (u + ((1-e)*v + e*u))) (by fun_prop)
  have ev := Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)
  have l := le_of_tendsto_of_tendsto ha ht (by
    filter_upwards [ev] with e he using (hb e he).1)
  have r := le_of_tendsto_of_tendsto ht hd (by
    filter_upwards [ev] with e he using (hb e he).2)
  simpa using And.intro l r

private theorem onePoint [MeasurableSingletonClass Ω] (h : Audit.A10234.claim_26) (hp : 0 < p) (hq : 0 < q)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Vec p} {Y : Ω → Vec q}
    (hx : Measurable X) (hy : Measurable Y) (ix : Integrable X μ) (iy : Integrable Y μ)
    {δ : ℝ} (hd : 0 < δ) (z : Ω) :
    let tail := {t : Vec p | 1 / δ < ‖t‖}
    let M := 16 * (∫ t in tail, invK t / cd p) * ∫ s, dev μ Y z s
    (∫ t in tail, dev μ X z t) ≤ M ∧
    M ≤ 16 * δ * 2 * (‖Y z‖ + ∫ u, ‖Y u‖ ∂μ) := by
  apply takeLimit
  intro e he
  let _ : IsProbabilityMeasure (mixLaw μ z e) := mixProb μ z he
  have hh := h p q 1 hp hq Nat.one_pos Ω (mixLaw μ z e) inferInstance X Y hx hy
    (mixInt ix z e) (mixInt iy z e) δ hd
  let Z : Fin 1 → Ω := fun _ => z
  have ha : Measure.pi (fun _ : Fin 1 => mixLaw μ z e) {Z} ≠ 0 := by
    rw [Measure.pi_singleton]
    simp [Z, mixLaw, add_apply, smul_apply, he.1.not_ge]
  have r := atPoint hh ha (0 : Fin 1)
  simp only [avg, Fin.sum_univ_one, Nat.cast_one, div_one, Z, scaleDev μ hx z he,
    scaleDev μ hy z he, integral_const_mul, mixFormula iy.norm z he, smul_eq_mul] at r
  simp only [mul_left_comm ((1-e)^2)]
  exact r

private theorem avgBound {α : Type} [MeasurableSpace α] {ν : Measure α}
    (hn : 0 < n) {a c₁ d₁ : ℝ} (hd : 0 ≤ d₁)
    (g : Fin n → α → ℝ) (f : Fin n → ℝ)
    (measEachTerm : ∀ i, AEStronglyMeasurable (g i) ν)
    (ng : ∀ i t, 0 ≤ g i t) (nf : ∀ i, 0 ≤ f i)
    (H : ∀ i, a ≤ c₁ * (∫ s, g i s ∂ν) ∧ c₁ * (∫ s, g i s ∂ν) ≤ d₁ * f i) :
    a ≤ c₁ * (∫ s, avg fun i => g i s ∂ν) ∧
    c₁ * (∫ s, avg fun i => g i s ∂ν) ≤ d₁ * avg f := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases hall : ∀ i, Integrable (g i) ν
  · unfold avg
    rw [integral_div, integral_finsetSum univ (fun i _ => hall i),
      ← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum]
    constructor
    · apply (le_div_iff₀ hn').mpr
      simpa [mul_comm a] using (sum_le_sum (s := (univ : Finset (Fin n)))
        (fun i _ => (H i).1))
    · exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => (H i).2)) hn'.le
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hbad : ¬ Integrable (fun s => avg fun i => g i s) ν := by
      intro hi
      apply hj
      refine (hi.const_mul (n:ℝ)).mono' (measEachTerm j) (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (ng j s), avg, mul_div_cancel₀ _ hn'.ne']
      exact single_le_sum (f := fun i => g i s) (fun i _ => ng i s) (mem_univ j)
    rw [integral_undef hbad, mul_zero]
    have hj' := (H j).1
    rw [integral_undef hj, mul_zero] at hj'
    exact ⟨hj', mul_nonneg hd (div_nonneg (sum_nonneg (fun i _ => nf i)) hn'.le)⟩

private theorem measDev (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → Vec q} (hy : Measurable Y) (z : Ω) :
    AEStronglyMeasurable (dev μ Y z) volume := by
  have eq : fc μ Y = MeasureTheory.charFun (μ.map Y) := by
    funext t
    rw [charFun_apply, integral_map hy.aemeasurable (by fun_prop)]
    simp [fc, ph, mul_comm Complex.I]
  have hc : Continuous (fc μ Y) := eq.symm ▸ continuous_charFun
  have hm : Continuous (fun t => ‖ph (Y z) t - fc μ Y t‖ ^ 2) := by
    unfold ph
    fun_prop
  have hk : Measurable (invK (d := q)) := by
    unfold invK
    fun_prop
  exact ((hm.measurable.mul hk).div_const (cd q)).aestronglyMeasurable

private theorem nonnegDev (μ : Measure Ω) (Y : Ω → Vec q) (z : Ω) (s : Vec q) :
    0 ≤ dev μ Y z s := by
  have cpos : 0 < cd q := by
    unfold cd
    exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  unfold dev invK
  positivity

private def chain (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q)
    (δ : ℝ) (Z : Fin n → Ω) (k : Fin n) : Prop :=
  let tail := {t : Vec p | 1 / δ < ‖t‖}
  let M := 16 * (∫ t in tail, invK t / cd p) * ∫ s, avg fun j => dev μ Y (Z j) s
  (∫ t in tail, dev μ X (Z k) t) ≤ M ∧
  M ≤ 16 * δ * 2 * avg (fun j => ‖Y (Z j)‖ + ∫ u, ‖Y u‖ ∂μ)

private theorem choosePairs [MeasurableSingletonClass Ω] (h : Audit.A10234.claim_26) (hp : 0 < p) (hq : 0 < q)
    (hn : 0 < n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Vec p} {Y : Ω → Vec q}
    (hx : Measurable X) (hy : Measurable Y) (ix : Integrable X μ) (iy : Integrable Y μ)
    {δ : ℝ} (hd : 0 < δ) (Z : Fin n → Ω) (k : Fin n)
    (pair : ∀ i, ∃ w, X w = X (Z k) ∧ Y w = Y (Z i)) :
    chain μ X Y δ Z k := by
  unfold chain
  refine avgBound hn (by positivity) (fun i => dev μ Y (Z i))
    (fun j => ‖Y (Z j)‖ + ∫ u, ‖Y u‖ ∂μ)
    (fun i => measDev μ hy (Z i)) (fun i => nonnegDev μ Y (Z i))
    (fun i => add_nonneg (norm_nonneg _) (integral_nonneg fun u => norm_nonneg _)) ?_
  intro i
  obtain ⟨w, ex, ey⟩ := pair i
  simpa only [dev, ex, ey] using onePoint h hp hq hx hy ix iy hd w

private abbrev Raw (d : ℕ) := Fin d → ℝ
private theorem linkNorm (x : Vec p) : Audit.A10234s26.eNorm p x.ofLp = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Audit.A10234s26.eNorm, Real.norm_eq_abs, sq_abs]

private theorem linkPhase (x t : Vec p) :
    Complex.exp (Complex.I * (((∑ i : Fin p, t.ofLp i * x.ofLp i) : ℝ) : ℂ)) =
    ph x t := by
  simp [ph, PiLp.inner_apply, mul_comm]

private theorem measureLink (X : Ω → Vec p)
    (hx : Measurable X) : Measurable (fun w => (X w).ofLp) :=
  (PiLp.volume_preserving_ofLp (Fin p)).measurable.comp hx

private theorem linkCF (μ : Measure Ω) (X : Ω → Vec p) (hx : Measurable X)
    (t : Vec p) : Audit.A10234s26.charFun p (μ.map (fun w => (X w).ofLp)) t.ofLp =
      fc μ X t := by
  unfold Audit.A10234s26.charFun fc
  have hc : Continuous (fun x : Raw p => (∑ i : Fin p, t.ofLp i * x i)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hd : Continuous (fun x : Raw p => Complex.exp (Complex.I *
      (((∑ i : Fin p, t.ofLp i * x i) : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hc))
  rw [integral_map (measureLink X hx).aemeasurable hd.aestronglyMeasurable]
  simp only [linkPhase]

private theorem linkPow (t : Vec p) :
    invK t = 1 / Audit.A10234s26.eNorm p t.ofLp ^ (1+p) := by
  rw [invK, linkNorm, ← Real.rpow_natCast]
  push_cast
  rw [add_comm (p:ℝ)]

private theorem linkMass (μ : Measure Ω) (X : Ω → Vec p) (hx : Measurable X) :
    (∫ x, Audit.A10234s26.eNorm p x ∂μ.map (fun w => (X w).ofLp)) = ∫ w, ‖X w‖ ∂μ := by
  have hn : Continuous (Audit.A10234s26.eNorm p) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
  rw [integral_map (measureLink X hx).aemeasurable hn.aestronglyMeasurable]
  simp only [linkNorm]

private theorem linkDev (μ : Measure Ω) (X : Ω → Vec p) (hx : Measurable X)
    (Z : Fin n → Ω) (k : Fin n) (t : Vec p) :
    devTerm p n (μ.map (fun w => (X w).ofLp)) (fun j => (X (Z j)).ofLp) k t.ofLp =
    ph (X (Z k)) t - fc μ X t := by
  simp only [devTerm, linkPhase, linkCF μ X hx]

private theorem linkTail (δ : ℝ) (g : Raw p → ℝ) :
    (∫ t in {x : Raw p | 1 / δ < eNorm p x}, g t ∂leb p) =
    ∫ t in {x : Vec p | 1 / δ < ‖x‖}, g t.ofLp := by
  have pv : MeasurePreserving (@WithLp.ofLp 2 (Raw p)) volume (leb p) :=
    PiLp.volume_preserving_ofLp (Fin p)
  have hem : MeasurableEmbedding (@WithLp.ofLp 2 (Raw p)) :=
    (MeasurableEquiv.toLp 2 (Raw p)).symm.measurableEmbedding
  rw [← pv.setIntegral_preimage_emb hem g]
  simp only [Set.preimage_ofPred_eq, linkNorm]

private theorem linkAll (g : Raw q → ℝ) :
    (∫ t, g t ∂leb q) = ∫ t : Vec q, g t.ofLp :=
  ((PiLp.volume_preserving_ofLp (Fin q)).integral_comp
    (MeasurableEquiv.toLp 2 (Raw q)).symm.measurableEmbedding g).symm

private theorem linkAvg (μ : Measure Ω) (Y : Ω → Vec q) (hy : Measurable Y)
    (Z : Fin n → Ω) (s : Vec q) :
    (1 / (n:ℝ) * ∑ j, ‖devTerm q n (μ.map (fun w => (Y w).ofLp))
      (fun i => (Y (Z i)).ofLp) j s.ofLp‖^2) /
      (c q * eNorm q s.ofLp ^ (1+q)) = avg (fun j => dev μ Y (Z j) s) := by
  simp only [linkDev μ Y hy Z, avg, dev, linkPow, cd, c, ← sum_div, ← sum_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private def rawChain (μ : Measure (Raw p)) (ν : Measure (Raw q)) (δ : ℝ)
    (x : Fin n → Raw p) (y : Fin n → Raw q) (k : Fin n) : Prop :=
  let T := {t : Raw p | 1 / δ < eNorm p t}
  let I := ∫ t in T, ‖devTerm p n μ x k t‖^2 / (c p * eNorm p t ^ (1+p)) ∂leb p
  let B := ∫ t in T, 1 / (c p * eNorm p t ^ (1+p)) ∂leb p
  let J := ∫ s, (1 / (n:ℝ) * ∑ j, ‖devTerm q n ν y j s‖^2) /
    (c q * eNorm q s ^ (1+q)) ∂leb q
  let M := 16 * B * J
  I ≤ M ∧ M ≤ 16 * δ * (2 / (n:ℝ)) * ∑ j, (eNorm q (y j) + ∫ u, eNorm q u ∂ν)

private theorem transfer (μ : Measure Ω) {X : Ω → Vec p} {Y : Ω → Vec q}
    (hx : Measurable X) (hy : Measurable Y) (δ : ℝ) (Z : Fin n → Ω) (k : Fin n) :
    rawChain (μ.map (fun w => (X w).ofLp)) (μ.map (fun w => (Y w).ofLp)) δ
      (fun i => (X (Z i)).ofLp) (fun i => (Y (Z i)).ofLp) k ↔ chain μ X Y δ Z k := by
  have li (t : Vec p) :
      ‖devTerm p n (μ.map (fun w => (X w).ofLp)) (fun i => (X (Z i)).ofLp) k t.ofLp‖^2 /
        (c p * eNorm p t.ofLp ^ (1+p)) = dev μ X (Z k) t := by
    rw [linkDev μ X hx Z, dev, linkPow]
    unfold cd c
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have lt (t : Vec p) :
      1 / (c p * eNorm p t.ofLp ^ (1+p)) = invK t / cd p := by
    rw [linkPow]
    unfold cd c
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have last (f : Fin n → ℝ) :
      16 * δ * (2 / (n:ℝ)) * ∑ j, f j = 16 * δ * 2 * avg f := by
    unfold avg
    ring
  simp only [rawChain, chain, linkTail, linkAll, li, lt, linkAvg μ Y hy Z,
    linkMass μ Y hy]
  simp only [linkNorm, last]

private theorem mapFirstMoment {μ : Measure Ω} {X : Ω → Vec p}
    (hx : Measurable X) (ix : Integrable X μ) :
    Integrable (Audit.A10234s26.eNorm p) (μ.map (fun w => (X w).ofLp)) := by
  have hn : Continuous (Audit.A10234s26.eNorm p) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
  rw [integrable_map_measure hn.aestronglyMeasurable (measureLink X hx).aemeasurable]
  simpa only [Function.comp_def, linkNorm] using ix.norm

private theorem fromRaw {μ : Measure (Raw p)}
    (h : Integrable (Audit.A10234s26.eNorm p) μ) :
    Integrable (WithLp.toLp 2 : Raw p → Vec p) μ := by
  have hm : Measurable (WithLp.toLp 2 : Raw p → Vec p) :=
    (PiLp.volume_preserving_toLp (Fin p)).measurable
  rw [← integrable_norm_iff hm.aestronglyMeasurable]
  simpa only [← linkNorm, WithLp.ofLp_toLp] using h

theorem solution : Audit.A10234.claim_26 ↔ Audit.A10234s26.claim_1 := by
  constructor
  · intro h p q n hp hq hn μ ν pμ pν iμ iν δ hd x y k
    let X : Raw p × Raw q → Vec p := fun w => WithLp.toLp 2 w.1
    let Y : Raw p × Raw q → Vec q := fun w => WithLp.toLp 2 w.2
    let Z : Fin n → Raw p × Raw q := fun j => (x j, y j)
    have hx : Measurable X :=
      (PiLp.volume_preserving_toLp (Fin p)).measurable.comp measurable_fst
    have hy : Measurable Y :=
      (PiLp.volume_preserving_toLp (Fin q)).measurable.comp measurable_snd
    have ix : Integrable X (μ.prod ν) :=
      measurePreserving_fst.integrable_comp_of_integrable (fromRaw iμ)
    have iy : Integrable Y (μ.prod ν) :=
      measurePreserving_snd.integrable_comp_of_integrable (fromRaw iν)
    have hc := choosePairs h hp hq hn hx hy ix iy hd Z k
      (fun j => ⟨(x k, y j), rfl, rfl⟩)
    have H := (transfer (μ.prod ν) hx hy δ Z k).mpr hc
    have ex : (μ.prod ν).map (fun w => (X w).ofLp) = μ := measurePreserving_fst.map_eq
    have ey : (μ.prod ν).map (fun w => (Y w).ofLp) = ν := measurePreserving_snd.map_eq
    rw [ex, ey] at H
    exact H
  · intro h p q n hp hq hn Ω inst μ pm X Y hx hy ix iy δ hd
    refine ae_of_all _ fun Z k => ?_
    apply (transfer μ hx hy δ Z k).mp
    exact h p q n hp hq hn _ _ inferInstance inferInstance
      (mapFirstMoment hx ix) (mapFirstMoment hy iy) δ hd
      (fun i => (X (Z i)).ofLp) (fun i => (Y (Z i)).ofLp) k

end Sub.S10796
