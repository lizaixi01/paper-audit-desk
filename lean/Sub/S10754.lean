import Audit.A10234
import Audit.A10234s3
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10754

open MeasureTheory ProbabilityTheory Real
open Audit.A10234 Audit.A10234s3
variable {p q n : ℕ} {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
private theorem double_avg (a : Tab n) :
    mean2 a = grandMean a := by
  unfold mean2 avg grandMean
  rw [← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ring

private theorem center (a : Tab n) :
    dc a = centeredMatrix a := by
  funext i j
  simp only [dc,centeredMatrix,rowMean,colMean, double_avg, avg,div_eq_mul_inv,one_mul]
  ring

omit [MeasurableSpace T] in
private theorem empirical (Z : ℕ → T → Pairs p q) (u : T) (k : ℕ) :
    Real.sqrt (vn2 Z k u) = sampleEmpDistCov p q k Z u := by
  have a : distTab (obsL Z u k) = empXMat p k (fun i => (Z i.val u).1) := by
    funext i j
    exact dist_eq_norm _ _
  have b : distTab (obsR Z u k) = empYMat q k (fun i => (Z i.val u).2) := by
    funext i j
    exact dist_eq_norm _ _
  rw [vn2,emp,rawProd,double_avg,a,b,center,center]
  rfl
private theorem iid_law {E : Type} [MeasurableSpace E] (ν : Measure T) (μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (Z : ℕ → T → E) (hz : ∀ i, Measurable (Z i)) :
    (iIndepFun Z ν ∧ ∀ i, ν.map (Z i) = μ) ↔ IsIidSample ν μ Z := by
  constructor
  · rintro ⟨hi,hl⟩ k
    have hv : Function.Injective (fun i : Fin k => i.val) := Fin.val_injective
    have hs := hi.precomp hv
    rw [hs.map_fun_eq_pi_map (fun i => (hz _).aemeasurable)]
    simp only [hl]
  · intro h
    have marg (i : ℕ) : ν.map (Z i) = μ := by
      let j : Fin (i+1) := ⟨i, Nat.lt_succ_self i⟩
      have hf : Measurable (fun w => fun l : Fin (i+1) => Z l.val w) :=
        Measurable.of_eval (fun l => hz l.val)
      have hp := (measurePreserving_eval (fun _ : Fin (i+1) => μ) j).map_eq
      rw [← h (i+1),Measure.map_map (measurable_pi_apply j) hf] at hp
      exact hp
    refine ⟨?_,marg⟩
    rw [iIndepFun_iff_finset]
    intro s
    let k := s.sup id + 1
    let g : ↥s → Fin k := fun i => ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f:=id) i.property)⟩
    have hg : Function.Injective g := fun i j e => Subtype.ext (congrArg Fin.val e)
    have hf : iIndepFun (fun i : Fin k => Z i.val) ν := by
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hz _).aemeasurable)]
      simp only [marg]
      exact h k
    exact hf.precomp (g:=g) hg
private theorem char_law {d : ℕ} (μ : Measure Ω) (X : Ω → Vec d) (hx : Measurable X) (t : Vec d) :
    Audit.A10234s3.charFun d (μ.map X) t = fc μ X t := by
  unfold Audit.A10234s3.charFun fc
  rw [integral_map hx.aemeasurable (by exact (by fun_prop : Continuous (fun x : Vec d =>
    Complex.exp (Complex.I * (inner ℝ t x : ℂ)))).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with w
  rw [ph,real_inner_comm t]

private theorem pop_law (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q)
    (hx : Measurable X) (hy : Measurable Y) :
    distCov p q (μ.map (fun w => (X w,Y w))) = Real.sqrt (popV2 μ X Y) := by
  have hm := hx.prodMk hy
  let P := μ.map (fun w => (X w,Y w))
  have hmx : margX p q P = μ.map X := Measure.map_map measurable_fst hm
  have hmy : margY p q P = μ.map Y := Measure.map_map measurable_snd hm
  have hj (z : Pairs p q) : jointCharFun p q P z.1 z.2 = joint μ X Y z := by
    unfold jointCharFun joint P
    rw [integral_map hm.aemeasurable (by exact (by fun_prop : Continuous (fun a : Pairs p q =>
      Complex.exp (Complex.I * ((inner ℝ z.1 a.1 + inner ℝ z.2 a.2 : ℝ) : ℂ)))).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [ph,Complex.ofReal_add, mul_add,Complex.exp_add,
      real_inner_comm z.1, real_inner_comm z.2]
  unfold distCov distCovSq popV2
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [hmx,hmy,hj z,char_law μ X hx,char_law μ Y hy]
  have hp (d : ℕ) (a : Vec d) : invK a = 1 / ‖a‖ ^ (d + 1) := by
    rw [invK,← Real.rpow_natCast ‖a‖ (d+1),Nat.cast_add,Nat.cast_one]
  rw [powerD,gap,hp,hp]
  change 1 / (cd p * cd q) * _ = _
  simp only [div_eq_mul_inv,mul_inv,one_mul]
  ring
private theorem moment {d : ℕ} (μ : Measure Ω) (X : Ω → Vec d) (hx : Measurable X) :
    Integrable (fun x : Vec d => ‖x‖) (μ.map X) ↔ Integrable X μ := by
  rw [integrable_map_measure (continuous_norm.aestronglyMeasurable) hx.aemeasurable]
  exact integrable_norm_iff hx.aestronglyMeasurable

theorem solution : Audit.A10234.claim_3 ↔ Audit.A10234s3.claim_1 := by
  constructor
  · intro h p q hp hq μ hμ hx hy T m ν hν Z hz hi
    obtain ⟨hs,hl⟩ := (iid_law ν μ Z hz).mpr hi
    have hm : μ.map (fun z => (z.1,z.2)) = μ := Measure.map_id
    have hz' : paired μ Prod.fst Prod.snd ν Z := by
      refine ⟨hs, fun i => ⟨hz i,?_⟩⟩
      rw [hl i,hm]
    have r := h p q hp hq (Pairs p q) μ hμ Prod.fst Prod.snd measurable_fst measurable_snd
      ((moment μ _ measurable_fst).mp hx) ((moment μ _ measurable_snd).mp hy) T ν hν Z hz'
    have he := pop_law μ Prod.fst Prod.snd measurable_fst measurable_snd
    rw [hm] at he
    simpa only [empirical,he] using r
  · intro h p q hp hq Ω m μ hμ X Y hx hy ix iy T v ν hν Z hz
    have hm := hx.prodMk hy
    let P := μ.map (fun w => (X w,Y w))
    have hP : IsProbabilityMeasure P := by
      constructor
      unfold P
      rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]
    have hmx : margX p q P = μ.map X := Measure.map_map measurable_fst hm
    have hmy : margY p q P = μ.map Y := Measure.map_map measurable_snd hm
    have ms := fun i => (hz.2 i).1
    have hi : IsIidSample ν P Z :=
      (iid_law ν P Z ms).mp ⟨hz.1,fun i => (hz.2 i).2⟩
    have r := h p q hp hq P hP (by rw [hmx]; exact (moment μ _ hx).mpr ix)
      (by rw [hmy]; exact (moment μ _ hy).mpr iy) T ν hν Z ms hi
    have he : distCov p q P = Real.sqrt (popV2 μ X Y) := pop_law μ X Y hx hy
    simpa only [empirical,he] using r

end Sub.S10754
