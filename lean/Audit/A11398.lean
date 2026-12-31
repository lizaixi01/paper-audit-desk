import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

lemma infoEntropyYoung {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    d * t + 1 ≤ klFun d + Real.exp t := by
  rcases hd.eq_or_lt with he | ht
  · rw [← he, klFun_zero, zero_mul, zero_add]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - Real.log d)) ht.le
  rw [Real.exp_sub, Real.exp_log ht, mul_div_cancel₀ _ ht.ne'] at h
  rw [klFun_apply]
  linarith only [h]

lemma infoKL {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ}
    (hf : Measurable f) (hk : klDiv P Q ≠ ∞)
    (hp : Integrable (fun x => Real.exp (f x)) Q)
    (hn : Integrable (fun x => Real.exp (-f x)) Q)
    (hb : (∫ x, Real.exp (f x) ∂Q) ≤ 1) :
    Integrable f P ∧ (∫ x, f x ∂P) ≤ (klDiv P Q).toReal := by
  obtain ⟨hac, hl⟩ := klDiv_ne_top_iff.mp hk
  let d := fun x => (P.rnDeriv Q x).toReal
  have hd (x : Ω) : 0 ≤ d x := ENNReal.toReal_nonneg
  have hi : Integrable (fun x => klFun (d x)) Q := (integrable_klFun_rnDeriv_iff hac).mpr hl
  have hdf : Integrable (fun x => d x * f x) Q := by
    refine ((hi.add hp).add hn).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Measure.measurable_rnDeriv P Q).ennreal_toReal.mul hf).aestronglyMeasurable
    · simp only [Pi.add_apply, Real.norm_eq_abs]
      apply abs_le.mpr
      constructor
      · linarith only [infoEntropyYoung (hd x) (-f x), Real.exp_pos (f x)]
      · linarith only [infoEntropyYoung (hd x) (f x), Real.exp_pos (-f x)]
  refine ⟨(integrable_toReal_rnDeriv_mul_iff hac).mp hdf, ?_⟩
  rw [← integral_toReal_rnDeriv_mul hac, toReal_klDiv_eq_integral_klFun hac]
  have h : (∫ x, d x * f x + 1 ∂Q) ≤ ∫ x, klFun (d x) + Real.exp (f x) ∂Q :=
    integral_mono (hdf.add (integrable_const (1 : ℝ))) (hi.add hp)
      (fun x => infoEntropyYoung (hd x) (f x))
  rw [integral_add hdf (integrable_const _), integral_add hi hp, integral_const,
    probReal_univ, one_smul] at h
  change (∫ x, d x * f x ∂Q) ≤ ∫ x, klFun (d x) ∂Q
  linarith only [h, hb]

lemma infoIID {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {l : Z → ℝ} {m σ : ℝ}
    (hs : ∀ t : ℝ, Integrable (fun z => Real.exp (t * (l z - m))) μ ∧
      (∫ z, Real.exp (t * (l z - m)) ∂μ) ≤ Real.exp (σ ^ 2 * t ^ 2 / 2)) (t : ℝ) :
    let G := fun s : Fin n → Z => Real.exp (t * (m - (∑ i, l (s i)) / (n : ℝ)))
    let M := Measure.pi (fun _ : Fin n => μ)
    Integrable G M ∧ (∫ s, G s ∂M) ≤ Real.exp ((σ ^ 2 / (n : ℝ)) * t ^ 2 / 2) := by
  intro G M
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let a := -t / (n : ℝ)
  let g := fun z => Real.exp (a * (l z - m))
  have hG : G = fun s : Fin n → Z => ∏ i, g (s i) := by
    funext s
    unfold G g
    rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    unfold a
    field_simp
    ring
  rw [hG]
  constructor
  · exact Integrable.fintype_prod (f := fun _ : Fin n => g) (μ := fun _ => μ)
      (fun _ => (hs a).1)
  · unfold M
    rw [integral_fintype_prod_eq_pow g, Fintype.card_fin]
    have hpos : 0 ≤ ∫ z, g z ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
    refine (pow_le_pow_left₀ hpos (hs a).2 n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    unfold a
    field_simp

lemma infoMix {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} {b : ℝ} (hf : Measurable F) (hp : ∀ p, 0 ≤ F p)
    (hs : ∀ y, Integrable (fun x => F (x, y)) μ ∧ (∫ x, F (x, y) ∂μ) ≤ b) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) ≤ b := by
  have hi : Integrable (fun y => ∫ x, F (x, y) ∂μ) ν := by
    refine (integrable_const b).mono_nonneg
      hf.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_ ?_
    · exact ae_of_all _ fun y => integral_nonneg fun x => hp (x, y)
    · exact ae_of_all _ fun y => (hs y).2
  have hprod : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => (hs y).1, ?_⟩
    have hnorm (p : X × Y) : ‖F p‖ = F p := Real.norm_of_nonneg (hp p)
    simpa only [hnorm] using hi
  refine ⟨hprod, ?_⟩
  rw [integral_prod_symm _ hprod]
  calc
    _ ≤ ∫ _ : Y, b ∂ν := integral_mono hi (integrable_const b) (fun y => (hs y).2)
    _ = b := by simp

lemma infoTransport {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : Ω → ℝ} {v : ℝ}
    (hg : Measurable g) (hk : klDiv P Q ≠ ∞)
    (hm : ∀ t : ℝ, Integrable (fun x => Real.exp (t * g x)) Q ∧
      (∫ x, Real.exp (t * g x) ∂Q) ≤ Real.exp (v * t ^ 2 / 2)) :
    Integrable g P ∧ |∫ x, g x ∂P| ≤ Real.sqrt (2 * v * (klDiv P Q).toReal) := by
  have h (t : ℝ) : Integrable (fun x => t * g x - v * t ^ 2 / 2) P ∧
      (∫ x, t * g x - v * t ^ 2 / 2 ∂P) ≤ (klDiv P Q).toReal := by
    refine infoKL ((hg.const_mul t).sub measurable_const) hk ?_ ?_ ?_
    · simp_rw [Real.exp_sub]
      exact (hm t).1.div_const _
    · simp_rw [neg_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
      exact (hm (-t)).1.const_mul _
    · simp_rw [Real.exp_sub]
      rw [integral_div]
      exact (div_le_one (Real.exp_pos _)).mpr (hm t).2
  have hi : Integrable g P := by
    have h1 := (h 1).1.add (integrable_const (v * 1 ^ 2 / 2))
    change Integrable (fun x => 1 * g x - v * 1 ^ 2 / 2 + v * 1 ^ 2 / 2) P at h1
    simpa only [sub_add_cancel, one_mul] using h1
  refine ⟨hi, Real.abs_le_sqrt ?_⟩
  have hq (t : ℝ) :
      0 ≤ v / 2 * (t * t) + (-(∫ x, g x ∂P)) * t + (klDiv P Q).toReal := by
    have ht := (h t).2
    rw [integral_sub (hi.const_mul t) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at ht
    linarith only [ht]
  have hd := discrim_le_zero hq
  rw [discrim, neg_sq] at hd
  linarith only [hd]

universe u v

-- [REPAIR] L166 and L256 divide by n, so n is positive. The scale σ is nonnegative.
-- [REPAIR] The loss is jointly measurable for L170 and has a finite mean at each w for L220.
-- [REPAIR] The MGF bound includes finiteness of each exponential moment (L220).
-- [REPAIR] A real expected gap requires integrability. We derive it for all finite I.
-- [REPAIR] For I infinite use the bound +∞ even at σ = 0, by extension from positive
-- scales. With a continuous draw, copying it and using the equality loss gives gap -1
-- even though every fixed hypothesis has loss zero almost surely.
def claim_1 : Prop :=
  ∀ (Z : Type u) (W : Type v) [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ), 0 < n →
  ∀ (K : Kernel (Fin n → Z) W) [IsMarkovKernel K] (ℓ : W × Z → ℝ),
    Measurable ℓ → (∀ p, 0 ≤ ℓ p) →
  ∀ σ : ℝ, 0 ≤ σ →
    let L := fun w : W => ∫ z, ℓ (w, z) ∂μ
    (∀ w : W, Integrable (fun z => ℓ (w, z)) μ ∧
      ∀ t : ℝ, Integrable (fun z => Real.exp (t * (ℓ (w, z) - L w))) μ ∧
        (∫ z, Real.exp (t * (ℓ (w, z) - L w)) ∂μ) ≤ Real.exp (σ ^ 2 * t ^ 2 / 2)) →
    let S := Measure.pi (fun _ : Fin n => μ)
    let P := S.compProd K
    let I := klDiv P (S.prod P.snd)
    let G := fun p : (Fin n → Z) × W => L p.2 - (∑ i, ℓ (p.2, p.1 i)) / (n : ℝ)
    (I ≠ ∞ → Integrable G P) ∧
    (Integrable G P → ENNReal.ofReal |∫ p, G p ∂P| ≤
      if I = ∞ then ∞ else ENNReal.ofReal (Real.sqrt (2 * σ ^ 2 / (n : ℝ) * I.toReal)))

theorem prove_claim_1 : claim_1 := by
  intro Z W _ _ μ _ n hn K _ ℓ hℓ _ σ _ L hs S P I G
  by_cases hk : I = ∞
  · refine ⟨fun h => (h hk).elim, fun _ => ?_⟩
    rw [ite_eq_left hk]
    exact le_top
  have hL : Measurable L := hℓ.stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable G := by
    refine (hL.comp measurable_snd).sub (Measurable.div_const ?_ _)
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  -- [REPAIR] L252 needs centering at each w before mixing, as L w may vary with w.
  have hm (t : ℝ) : Integrable (fun x => Real.exp (t * G x)) (S.prod P.snd) ∧
      (∫ x, Real.exp (t * G x) ∂S.prod P.snd) ≤ Real.exp ((σ ^ 2 / (n : ℝ)) * t ^ 2 / 2) := by
    refine infoMix (hG.const_mul t).exp (fun _ => (Real.exp_pos _).le) fun w => ?_
    exact infoIID (μ := μ) (l := fun z => ℓ (w, z)) (m := L w) (σ := σ) hn (hs w).2 t
  obtain ⟨hgi, hgb⟩ := infoTransport (P := P) (Q := S.prod P.snd)
    (v := σ ^ 2 / (n : ℝ)) hG hk hm
  refine ⟨fun _ => hgi, fun _ => ?_⟩
  rw [ite_eq_right hk, mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal hgb

end Audit.A11398
