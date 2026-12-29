import Mathlib
import Audit.A10234
import Audit.A10234s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s18

open MeasureTheory Audit.A10234
open Audit.A10234s18 hiding Vec
open scoped RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {p q : ℕ} {μ : Measure Ω}
  {X : Ω → Vec p} {Y : Ω → Vec q}

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev lawX (X : Ω → Vec p) := fun w => (X w).ofLp
private abbrev lawXY (X : Ω → Vec p) (Y : Ω → Vec q) := fun w => (lawX X w,lawX Y w)
private abbrev Law (p q : ℕ) := Measure (V p × V q)

private theorem cp (d : ℕ) : 0 < cd d :=
  div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

private theorem mag (x : Vec p) : eNorm p x.ofLp = ‖x‖ := by
  simp only [Audit.A10234s18.eNorm,EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]

private theorem dp (x t : Vec p) : eInner p t.ofLp x.ofLp = ⟪x,t⟫ := by
  simp [eInner,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

private theorem lawMeas (mx : Measurable X) : Measurable (lawX X) :=
  (WithLp.measurable_ofLp 2 _).comp mx

private theorem noZero (hp : 0 < p) : ∀ᵐ x : Vec p, x ≠ 0 := by
  letI : NeZero p := ⟨hp.ne'⟩
  exact Measure.ae_ne _ _

private theorem singleWeight (t : Vec p) (ht : t ≠ 0) (a : ℝ) :
    ENNReal.ofReal a * weightX p t.ofLp = ENNReal.ofReal (a * invK t / cd p) := by
  have pos := norm_pos_iff.mpr ht
  have pe : ‖t‖^((p:ℝ)+1) = ‖t‖^(1+p) := by
    rw [← Real.rpow_natCast ‖t‖ (1+p)]
    push_cast
    rw [add_comm (1:ℝ)]
  have e : a * invK t / cd p = a / (cd p * ‖t‖^(1+p)) := by
    rw [invK,pe,← mul_div_assoc,mul_one,div_div,mul_comm (cd p)]
  rw [e,ENNReal.ofReal_div_of_pos (mul_pos (cp p) (pow_pos pos _))]
  unfold weightX
  rw [mag]
  rfl

private theorem doubleWeight (t : Vec p) (s : Vec q) (ht : t ≠ 0) (hs : s ≠ 0) (a : ℝ) :
    ENNReal.ofReal a * weightJoint p q t.ofLp s.ofLp =
       ENNReal.ofReal (a * (invK t * invK s) / (cd p * cd q)) := by
  have pos := norm_pos_iff.mpr ht
  have pos' := norm_pos_iff.mpr hs
  have e : a * (invK t * invK s) / (cd p * cd q) = a / (cd p * cd q * ‖t‖^(1+p) * ‖s‖^(1+q)) := by
    have aux {d : ℕ} (v : Vec d) : invK v = 1/‖v‖^(1+d) := by
      rw [invK,← Real.rpow_natCast ‖v‖ (1+d)]
      push_cast
      rw [add_comm (1:ℝ)]
    rw [aux,aux]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have z := cp p
  have w := cp q
  rw [e,ENNReal.ofReal_div_of_pos (by positivity)]
  unfold weightJoint
  rw [mag,mag]
  rfl

variable {ν : Law p q}

private theorem xchar (hm : MeasurePreserving (lawXY X Y) μ ν) (t : Vec p) :
    charX ν t.ofLp = fc μ X t := by
  rw [charX,← hm.map_eq,integral_map hm.measurable.aemeasurable
     (by apply Measurable.aestronglyMeasurable;unfold eInner;fun_prop)]
  simp only [lawXY,lawX,dp,fc,ph]

private theorem ychar (hm : MeasurePreserving (lawXY X Y) μ ν) (s : Vec q) :
    charY ν s.ofLp = fc μ Y s := by
  rw [charY,← hm.map_eq,integral_map hm.measurable.aemeasurable
     (by apply Measurable.aestronglyMeasurable;unfold eInner;fun_prop)]
  simp only [lawXY,lawX,dp,fc,ph]

private theorem jointchar (hm : MeasurePreserving (lawXY X Y) μ ν) (t : Vec p) (s : Vec q) :
    charJoint ν t.ofLp s.ofLp = joint μ X Y (t,s) := by
  rw [charJoint,← hm.map_eq,integral_map hm.measurable.aemeasurable
     (by apply Measurable.aestronglyMeasurable;unfold eInner;fun_prop)]
  simp only [lawXY,lawX,dp,joint,ph,Complex.ofReal_add,mul_add,Complex.exp_add]

private noncomputable def M18 (μ : Measure Ω) (X : Ω → Vec p) :=
  ∫⁻ t, ENNReal.ofReal (mg μ X t)
private noncomputable def D18 (μ : Measure Ω) (X : Ω → Vec p) :=
  ∫⁻ z, ENNReal.ofReal ‖X z.1 - X z.2‖ ∂μ.prod μ
private noncomputable def H18 (μ : Measure Ω) (X : Ω → Vec p) :=
  ∫⁻ z, ∫⁻ t, ENNReal.ofReal (hhD X z t) ∂volume ∂μ.prod μ
private noncomputable def J18 (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) :=
  ∫⁻ z, ENNReal.ofReal (powerD μ X Y z)
private noncomputable def B18 (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) :=
  ∫⁻ w, ENNReal.ofReal (‖X w‖ + ‖Y w‖) ∂μ

private theorem momentMap (hm : MeasurePreserving (lawXY X Y) μ ν) :
    firstMoment ν = B18 μ X Y := by
  rw [firstMoment,← hm.map_eq,lintegral_map (by unfold Audit.A10234s18.eNorm;fun_prop) hm.measurable]
  simp only [lawXY,lawX,mag,B18]

private theorem leb (d : ℕ) : lebesgue d = (volume : Measure (V d)) := rfl

private theorem marginalMap (hp : 0 < p) (hq : 0 < q)
    (hm : MeasurePreserving (lawXY X Y) μ ν) :
    productBound ν = M18 μ X * M18 μ Y := by
  unfold productBound marginalIntegralX marginalIntegralY
  rw [leb,leb]
  congr 1
  · rw [← (PiLp.volume_preserving_ofLp (Fin p)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (V p)).symm.measurableEmbedding]
    apply lintegral_congr_ae
    filter_upwards [noZero hp] with t ht
    rw [xchar hm,singleWeight t ht]
    rfl
  · rw [← (PiLp.volume_preserving_ofLp (Fin q)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (V q)).symm.measurableEmbedding]
    apply lintegral_congr_ae
    filter_upwards [noZero hq] with s hs
    rw [ychar hm]
    exact singleWeight s hs _

private theorem jointMap (hp : 0 < p) (hq : 0 < q)
    (hm : MeasurePreserving (lawXY X Y) μ ν) :
    jointIntegral ν = J18 μ X Y := by
  have hm' := (PiLp.volume_preserving_ofLp (Fin p)).prod (PiLp.volume_preserving_ofLp (Fin q))
  have he := (MeasurableEquiv.toLp 2 (V p)).symm.measurableEmbedding.prodMap
     (MeasurableEquiv.toLp 2 (V q)).symm.measurableEmbedding
  rw [jointIntegral,leb,leb,← hm'.lintegral_comp_emb he]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (noZero hp),
    Measure.quasiMeasurePreserving_snd.ae (noZero hq)] with z hz hz'
  simp only [Prod.map, jointchar hm,xchar hm,ychar hm]
  exact doubleWeight _ _ hz hz' _

private theorem Xdist [IsProbabilityMeasure μ] (mx : Measurable X) :
    (∫⁻ zz : V p × V p, ENNReal.ofReal (Audit.A10234s18.eNorm p (zz.1-zz.2))
       ∂(μ.map (lawX X)).prod (μ.map (lawX X))) = D18 μ X := by
  have mm := lawMeas mx
  rw [Measure.map_prod_map μ μ mm mm,lintegral_map (by unfold Audit.A10234s18.eNorm;fun_prop) (mm.prodMap mm)]
  exact lintegral_congr fun z => congrArg ENNReal.ofReal (mag (X z.1 - X z.2))

private theorem Xcos [IsProbabilityMeasure μ] (hp : 0 < p) (mx : Measurable X) :
    (∫⁻ zz : V p × V p, cosKernelX p zz ∂(μ.map (lawX X)).prod (μ.map (lawX X))) = H18 μ X := by
  have mm := lawMeas mx
  have mc : Measurable (cosKernelX p) := by
    unfold cosKernelX
    simp only [leb]
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry eInner weightX Audit.A10234s18.eNorm
    fun_prop
  rw [Measure.map_prod_map μ μ mm mm,lintegral_map mc (mm.prodMap mm)]
  apply lintegral_congr
  intro z
  rw [cosKernelX,leb,← (PiLp.volume_preserving_ofLp (Fin p)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (V p)).symm.measurableEmbedding]
  apply lintegral_congr_ae
  filter_upwards [noZero hp] with t ht
  simp only [Prod.map,lawX,← WithLp.ofLp_sub,dp,singleWeight t ht,hhD,sing,diffCos,invK,mul_one_div]

private theorem distanceMaps [IsProbabilityMeasure μ] (hp : 0 < p) (hq : 0 < q)
    (mx : Measurable X) (my : Measurable Y) (hm : MeasurePreserving (lawXY X Y) μ ν) :
    normBound ν = D18 μ X * D18 μ Y ∧ cosBound ν = H18 μ X * H18 μ Y := by
  have x : margX ν = μ.map (lawX X) := by
    rw [margX,← hm.map_eq,Measure.map_map measurable_fst hm.measurable];rfl
  have y : margY ν = μ.map (lawX Y) := by
    rw [margY,← hm.map_eq,Measure.map_map measurable_snd hm.measurable];rfl
  constructor
  · unfold normBound normExpectationX normExpectationY
    rw [x,y,Xdist mx,Xdist my]
  · unfold cosBound cosExpectationX cosExpectationY
    rw [x,y,Xcos hp mx]
    rw [← Xcos hq my]
    rfl
private def Bound18 : Prop :=
  ∀ {m n : ℕ}, 0 < m → 0 < n → ∀ {A : Type} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] (U : A → Vec m) (W : A → Vec n),
    Measurable U → Measurable W → Integrable U P → Integrable W P →
    J18 P U W ≤ M18 P U * M18 P W ∧ M18 P U * M18 P W = H18 P U * H18 P W ∧
    H18 P U * H18 P W = D18 P U * D18 P W ∧ D18 P U * D18 P W < ⊤

private theorem second18 : Audit.A10234s18.claim_1 ↔ Bound18 := by
  constructor
  · intro h p q hp hq A sa P pr U W mu mw iu iw
    let f := lawXY U W
    have mf : Measurable f := (lawMeas mu).prodMk (lawMeas mw)
    have m : MeasurePreserving f P (P.map f) := ⟨mf,rfl⟩
    have hi : firstMoment (P.map f) < ⊤ := by
      rw [momentMap m]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun w =>
        add_nonneg (norm_nonneg (U w)) (norm_nonneg (W w)))).mp (iu.norm.add iw.norm).2
    have a := h p q hp hq (P.map f) (show IsProbabilityMeasure (P.map f) from ⟨by rw [Measure.map_apply mf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩) hi
    obtain ⟨d,c⟩ := distanceMaps hp hq mu mw m
    rwa [jointMap hp hq m,marginalMap hp hq m,c,d] at a
  · intro h p q hp hq P prob fin
    let U : V p × V q → Vec p := fun z => WithLp.toLp 2 z.1
    let W : V p × V q → Vec q := fun z => WithLp.toLp 2 z.2
    have mu : Measurable U := (WithLp.measurable_toLp _ _).comp measurable_fst
    have mw : Measurable W := (WithLp.measurable_toLp _ _).comp measurable_snd
    have m : MeasurePreserving (lawXY U W) P P := ⟨measurable_id,Measure.map_id⟩
    rw [momentMap m] at fin
    have hi : Integrable (fun z => ‖U z‖ + ‖W z‖) P :=
      ⟨(mu.norm.add mw.norm).aestronglyMeasurable,
       (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z =>
          add_nonneg (norm_nonneg (U z)) (norm_nonneg (W z)))).mpr fin⟩
    have iu : Integrable U P :=
      hi.mono' mu.aestronglyMeasurable (Filter.Eventually.of_forall fun z => le_add_of_nonneg_right (norm_nonneg _))
    have iw : Integrable W P :=
      hi.mono' mw.aestronglyMeasurable (Filter.Eventually.of_forall fun z => le_add_of_nonneg_left (norm_nonneg _))
    obtain ⟨d,c⟩ := distanceMaps hp hq mu mw m
    rw [jointMap hp hq m,marginalMap hp hq m,c,d]
    exact h hp hq P U W mu mw iu iw

variable [IsProbabilityMeasure μ]

private theorem mpos (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec p) : 0 ≤ mg μ X := by
  intro t
  have e : ‖fc μ X t‖ ≤ 1 := by
    have g : ∀ᵐ w ∂μ, ‖ph (X w) t‖ ≤ 1 :=
      Filter.Eventually.of_forall fun w => by rw [ph,mul_comm,Complex.norm_exp_ofReal_mul_I]
    simpa [fc] using norm_integral_le_of_norm_le_const g
  have e' : ‖fc μ X t‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) e 2
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr e') (by unfold invK;positivity)) (cp _).le

private theorem jpos (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) : 0 ≤ powerD μ X Y := by
  intro z
  have a := cp p
  have b := cp q
  unfold powerD invK
  positivity

private theorem poshh (X : Ω → Vec p) (z : Ω × Ω) : 0 ≤ hhD X z := by
  intro t
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)) (cp _).le

private theorem hpos (μ : Measure Ω) (X : Ω → Vec p) : 0 ≤ meanH μ X :=
  integral_nonneg (fun z => integral_nonneg (poshh _ z))

private theorem dpos (μ : Measure Ω) (X : Ω → Vec p) : 0 ≤ meanD μ X :=
  integral_nonneg (fun z => norm_nonneg _)

private theorem fcM (μ : Measure Ω) [IsProbabilityMeasure μ] (mx : Measurable X) : Measurable (fc μ X) := by
  unfold fc
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry ph
  fun_prop

private theorem mMeas (μ : Measure Ω) [IsProbabilityMeasure μ] (mx : Measurable X) :
    Measurable (mg μ X) := by
  have a := fcM μ mx
  unfold mg invK
  fun_prop

private theorem jMeas (μ : Measure Ω) [IsProbabilityMeasure μ] (mx : Measurable X) (my : Measurable Y) :
    Measurable (powerD μ X Y) := by
  have a := fcM μ mx
  have b := fcM μ my
  have c : Measurable (joint μ X Y) := by
    unfold joint
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry ph
    fun_prop
  unfold powerD gap invK
  fun_prop

private def regular18 : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {A : Type} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] (U : A → Vec m), Measurable U → Integrable U P → Integrable (mg P U)

private theorem regFirst (h : Audit.A10234.claim_18) : regular18 := by
  intro m hm A sa P pr U mu iu
  exact (h m m hm hm A P pr U U mu mu iu iu).2.1

private theorem regSecond (h : Bound18) : regular18 := by
  intro m hm A sa P pr U mu iu
  obtain ⟨_,b,c,d⟩ := h hm hm P U U mu mu iu iu
  rw [← c,← b] at d
  refine ⟨(mMeas P mu).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (mpos P U))).mpr ?_⟩
  rcases ENNReal.mul_lt_top_iff.mp d with g|g|g
  · exact g.1
  · exact g.trans_lt ENNReal.zero_lt_top
  · exact g.trans_lt ENNReal.zero_lt_top

private theorem integrablehh (reg : regular18) (hp : 0 < p) (X : Ω → Vec p) (z : Ω × Ω) :
    Integrable (hhD X z) := by
  let x := X z.1-X z.2
  let a := ENNReal.ofReal (1/2)
  let P := a • Measure.dirac x + a • Measure.dirac (0 : Vec p)
  have ha : (1:ℝ)/2 ≥ 0 := by norm_num
  haveI ip : IsProbabilityMeasure P := by
    constructor
    have m : a+a=1 := by
      unfold a
      rw [← ENNReal.ofReal_add ha ha,show (1:ℝ)/2+1/2=1 by norm_num,ENNReal.ofReal_one]
    simp only [P,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
       smul_eq_mul,mul_one,m]
  have it {E : Type} [NormedAddCommGroup E] (f : Vec p → E) : Integrable f P :=
    ((integrable_dirac (f:=f) (a:=x) (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (f:=f) (a:=0) (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
  have eq (t : Vec p) : fc P id t = (ph x t + 1)/2 := by
    unfold fc P a
    rw [integral_add_measure ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
        ENNReal.toReal_ofReal ha,Complex.real_smul,Complex.real_smul]
    simp [ph]
    <;> ring
  have e (t : Vec p) : 2 * (1-‖fc P id t‖^2) = 1 - Real.cos ⟪x,t⟫ := by
    have n : Complex.normSq (ph x t) = 1 := by
      rw [Complex.normSq_eq_norm_sq,ph,mul_comm,Complex.norm_exp_ofReal_mul_I,one_pow]
    have re : (ph x t).re = Real.cos ⟪x,t⟫ := by
      rw [ph,mul_comm,Complex.exp_ofReal_mul_I_re]
    rw [eq,norm_div,div_pow,Complex.sq_norm,Complex.normSq_add,n]
    simp [re]
    <;> ring
  refine ((reg hp P id measurable_id (it _)).const_mul 2).congr ?_
  refine Filter.Eventually.of_forall fun t => ?_
  change 2 * ((1-‖fc P id t‖^2) * invK t / cd p) =
    (1-Real.cos ⟪x,t⟫) / ‖t‖^((p:ℝ)+1) / cd p
  rw [← e, invK]
  ring

private theorem asRealH (reg : regular18) (hp : 0 < p) (X : Ω → Vec p) (z : Ω × Ω) :
    (∫⁻ t, ENNReal.ofReal (hhD X z t)) = ENNReal.ofReal (∫ t, hhD X z t) :=
  (ofReal_integral_eq_lintegral_ofReal (integrablehh reg hp X z)
    (Filter.Eventually.of_forall (poshh _ _))).symm

private theorem HD (h : Audit.A10234.claim_18) (hp : 0 < p) (mx : Measurable X)
    (ix : Integrable X μ) : H18 μ X = ENNReal.ofReal (meanH μ X) := by
  obtain ⟨_,_,_,_,_,eq,d,_⟩ := h p p hp hp Ω μ inferInstance X X mx mx ix ix
  have i : Integrable (fun z => ∫ t, hhD X z t) (μ.prod μ) := by
    by_cases z : meanH μ X = 0
    · rw [z,zero_mul,eq_comm,mul_eq_zero,or_self] at eq
      have a := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) d).mp eq
      refine (integrable_zero _ _ _).congr ?_
      filter_upwards [a] with w hw
      change ‖X w.1-X w.2‖ = 0 at hw
      simp [hhD,sing,diffCos,norm_eq_zero.mp hw]
    · exact by_contra fun g => z (integral_undef g)
  unfold H18
  simp only [asRealH (regFirst h) hp]
  exact (ofReal_integral_eq_lintegral_ofReal i
    (Filter.Eventually.of_forall fun z => integral_nonneg (poshh X z))).symm
private theorem HHreal (r : regular18) (hp : 0 < p) (mx : Measurable X) :
    (H18 μ X).toReal = meanH μ X := by
  have m : StronglyMeasurable (fun z => ∫ t, hhD X z t) := by
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry hhD sing diffCos
    fun_prop
  unfold H18 meanH
  simp only [asRealH r hp]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => integral_nonneg (poshh X z)) m.aestronglyMeasurable).symm

private theorem valD (i : Integrable X μ) : D18 μ X = ENNReal.ofReal (meanD μ X) :=
  (ofReal_integral_eq_lintegral_ofReal ((i.comp_fst μ).sub (i.comp_snd μ)).norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)).symm

private theorem valM (i : Integrable (mg μ X)) :
    M18 μ X = ENNReal.ofReal (∫ t, mg μ X t) :=
  (ofReal_integral_eq_lintegral_ofReal i (Filter.Eventually.of_forall (mpos μ X))).symm

private theorem valJ (i : Integrable (powerD μ X Y)) :
    J18 μ X Y = ENNReal.ofReal (popV2 μ X Y) :=
  (ofReal_integral_eq_lintegral_ofReal i (Filter.Eventually.of_forall (jpos μ X Y))).symm

theorem solution : Audit.A10234.claim_18 ↔ Audit.A10234s18.claim_1 := by
  rw [second18]
  constructor
  · intro h p q hp hq A sa P pr U W mu mw iu iw
    obtain ⟨i,ix,iy,a,b,c,_,_⟩ := h p q hp hq A P pr U W mu mw iu iw
    have m := integral_nonneg (μ:=volume) (mpos P U)
    rw [valJ i,valM ix,valM iy,HD h hp mu iu,HD h hq mw iw,valD iu,valD iw,
      ← ENNReal.ofReal_mul m,← ENNReal.ofReal_mul (hpos P U),← ENNReal.ofReal_mul (dpos P U)]
    exact ⟨ENNReal.ofReal_le_ofReal a,congrArg _ b,congrArg _ c,ENNReal.ofReal_lt_top⟩
  · intro h p q hp hq A sa P pr U W mu mw iu iw
    obtain ⟨a,b,c,d⟩ := h hp hq P U W mu mw iu iw
    have f : M18 P U * M18 P W < ⊤ := by rwa [b,c]
    have j : Integrable (powerD P U W) :=
      ⟨(jMeas P mu mw).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (jpos P U W))).mpr (a.trans_lt f)⟩
    have ix := regSecond h hp P U mu iu
    have iy := regSecond h hq P W mw iw
    have ht := congrArg ENNReal.toReal b
    have hd := congrArg ENNReal.toReal c
    have x := integral_nonneg (μ:=volume) (mpos P U)
    have y := integral_nonneg (μ:=volume) (mpos P W)
    rw [valJ j,valM ix,valM iy,← ENNReal.ofReal_mul x] at a
    rw [valM ix,valM iy,← ENNReal.ofReal_mul x,ENNReal.toReal_ofReal (mul_nonneg x y),
      ENNReal.toReal_mul,HHreal (regSecond h) hp mu,HHreal (regSecond h) hq mw] at ht
    rw [ENNReal.toReal_mul,HHreal (regSecond h) hp mu,HHreal (regSecond h) hq mw,valD iu,valD iw,
      ← ENNReal.ofReal_mul (dpos P U),ENNReal.toReal_ofReal (mul_nonneg (dpos P U) (dpos P W))] at hd
    exact ⟨j,ix,iy,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg x y)).mp a,ht,hd,
      ((iu.comp_fst P).sub (iu.comp_snd P)).norm,((iw.comp_fst P).sub (iw.comp_snd P)).norm⟩

end Sub.S10234s18
