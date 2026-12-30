import Audit.A10234
import Audit.A10234s16
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11228

open MeasureTheory ProbabilityTheory Filter Topology
open Audit.A10234
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {w : ℝ × ℝ → ℝ} {ε : ℝ}


omit [IsProbabilityMeasure μ] in
theorem phiW (mx : Measurable X) (a b : ℝ) :
    (∫ u, char (a * (b * X u)) ∂μ) = charFun (μ.map X) (b*a) := by
  rw [charFun_apply_real, integral_map mx.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold char
  exact congrArg Complex.exp (by push_cast; ring)

omit [IsProbabilityMeasure μ] in
theorem diagW (mx : Measurable X) (e : ℝ) (a b : ℝ) :
    (∫ u, char (a * (e * X u)+b * (e * X u)) ∂μ) = charFun (μ.map X) (e*(a+b)) := by
  simp_rw [← add_mul]
  exact phiW mx _ _

noncomputable def deltaW (ν : Measure ℝ) (e : ℝ) (z : ℝ × ℝ) :=
  charFun ν (e*(z.1+z.2)) - charFun ν (e*z.1) * charFun ν (e*z.2)

omit [IsProbabilityMeasure μ] in
theorem diagIntegralW (mx : Measurable X) (w : ℝ × ℝ → ℝ) (e : ℝ) :
    epsV μ X X w e = ∫ z, ‖deltaW (μ.map X) e z‖ ^ 2 * w z := by
  unfold epsV deltaW
  simp_rw [diagW mx, phiW mx]

omit [IsProbabilityMeasure μ] in
theorem selfCharW (mx : Measurable X) (t : WithLp 2 (ℝ × ℝ)) :
    charFun (μ.map (fun u => WithLp.toLp 2 (X u,X u))) t =
    charFun (μ.map X) (t.ofLp.1+t.ofLp.2) := by
  have m : Measurable (fun u => WithLp.toLp 2 (X u,X u)) := by fun_prop
  rw [charFun_apply, integral_map m.aemeasurable (by fun_prop), charFun_apply_real,
    integral_map mx.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [WithLp.prod_inner_apply, add_mul]

theorem zeroDiagW (mx : Measurable X) (hx : MemLp X 2 μ) (hz : variance X μ = 0)
    (w : ℝ × ℝ → ℝ) (e : ℝ) : epsV μ X X w e = 0 := by
  let m := ∫ u, X u ∂μ
  have f (t : ℝ) : charFun (μ.map X) t = Complex.exp (t*m*Complex.I) := by
    rw [charFun_apply_real, integral_map mx.aemeasurable (by fun_prop)]
    have h : (fun u => Complex.exp ((t:ℂ)*X u*Complex.I)) =ᵐ[μ]
        (fun _ => Complex.exp ((t:ℂ)*m*Complex.I)) := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hx hz] with u hu
      rw [hu]
    rw [integral_congr_ae h]
    simp
  rw [diagIntegralW mx]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun z => ?_
  simp [deltaW,f,mul_add,add_mul,Complex.exp_add]

theorem posDiagW (mx : Measurable X) (hx : MemLp X 2 μ) (vx : 0 < variance X μ)
    (hw : ∀ z, 0 < w z) (iw : Integrable w) (he : 0 < ε) : 0 < epsV μ X X w ε := by
  let ν := μ.map X
  have : IsProbabilityMeasure ν := ⟨by rw [show ν = μ.map X from rfl, Measure.map_apply mx MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let F := deltaW ν ε
  have cf : Continuous F := by
    unfold F deltaW
    exact (continuous_charFun.comp (continuous_const.mul (continuous_fst.add continuous_snd))).sub
      ((continuous_charFun.comp (continuous_const.mul continuous_fst)).mul
        (continuous_charFun.comp (continuous_const.mul continuous_snd)))
  have nonneg : 0 ≤ fun z => ‖F z‖^2 * w z := fun z =>
    mul_nonneg (sq_nonneg _) (hw z).le
  have hi : Integrable (fun z => ‖F z‖^2 * w z) := by
    refine (iw.const_mul 4).mono' ((cf.norm.pow 2).aestronglyMeasurable.mul iw.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    have c (a : ℝ) : ‖charFun ν a‖ ≤ 1 := norm_charFun_le_one _
    have b : ‖F z‖ ≤ 2 := by
      unfold F deltaW
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact (add_le_add (c _) (mul_le_mul (c _) (c _) (norm_nonneg _) zero_le_one)).trans (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg z)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (F z)]) (hw z).le
  rw [diagIntegralW mx]
  change 0 < ∫ z, ‖F z‖^2 * w z
  refine lt_of_le_of_ne (integral_nonneg nonneg) ?_
  intro eq
  have za := (integral_eq_zero_iff_of_nonneg nonneg hi).mp eq.symm
  have zv : F = 0 := by
    apply (cf.ae_eq_iff_eq volume continuous_const).mp
    filter_upwards [za] with z hz
    change ‖F z‖^2 * w z = 0 at hz
    change F z = 0
    simpa using (mul_eq_zero.mp hz).resolve_right (hw z).ne'
  have ind : IndepFun X X μ := by
    apply (indepFun_iff_charFun_prod mx.aemeasurable mx.aemeasurable).mpr
    intro t
    rw [selfCharW mx]
    have b := congrFun zv (t.ofLp.1 / ε, t.ofLp.2 / ε)
    simp only [F,deltaW,Pi.zero_apply,mul_add,mul_div_cancel₀ _ he.ne'] at b
    exact sub_eq_zero.mp b
  have e := ind.covariance_eq_zero hx hx
  rw [covariance_self mx.aemeasurable] at e
  exact vx.ne' e

open Audit.A10234s16
noncomputable def lawW (μ : Measure Ω) (X Y : Ω → ℝ) :=
  μ.map (fun u => (X u,Y u))

omit [IsProbabilityMeasure μ] in
theorem marginalW (mx : Measurable X) (my : Measurable Y) :
    marginalX (lawW μ X Y) = μ.map X ∧ marginalY (lawW μ X Y) = μ.map Y := by
  unfold marginalX marginalY lawW
  rw [Measure.map_map measurable_fst (mx.prodMk my), Measure.map_map measurable_snd (mx.prodMk my)]
  exact ⟨rfl,rfl⟩

omit [IsProbabilityMeasure μ] in
theorem varW (mx : Measurable X) (w : ℝ × ℝ → ℝ) (e : ℝ) :
    distanceVarSq (μ.map X) w e = epsV μ X X w e := by
  have f (t : ℝ) : Audit.A10234s16.charFun (μ.map X) t = MeasureTheory.charFun (μ.map X) t := by
    rw [Audit.A10234s16.charFun,charFun_apply_real]
    simp [mul_comm Complex.I]
  rw [diagIntegralW mx, distanceVarSq]
  simp_rw [Complex.normSq_eq_norm_sq,f]
  rfl

omit [IsProbabilityMeasure μ] in
theorem covW (mx : Measurable X) (my : Measurable Y) (w : ℝ × ℝ → ℝ) (e : ℝ) :
    distanceCovSq (lawW μ X Y) w e = epsV μ X Y w e := by
  unfold distanceCovSq
  rw [(marginalW mx my).1,(marginalW mx my).2]
  unfold epsV
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Complex.normSq_eq_norm_sq, jointCharFun,lawW,integral_map (mx.prodMk my).aemeasurable (by fun_prop),
    Audit.A10234s16.charFun,Audit.A10234s16.charFun,integral_map mx.aemeasurable (by fun_prop),
    integral_map my.aemeasurable (by fun_prop)]
  simp only [char,mul_assoc,mul_left_comm e]

omit [IsProbabilityMeasure μ] in
theorem momentsW (mx : Measurable X) (my : Measurable Y) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    finiteVariance (lawW μ X Y) ∧
    pearsonRhoSq (lawW μ X Y) = (covariance X Y μ / Real.sqrt (variance X μ * variance Y μ))^2 := by
  unfold lawW
  have m := (mx.prodMk my).aemeasurable (μ := μ)
  constructor
  · constructor
    · rw [integrable_map_measure (by fun_prop) m]
      exact hx.integrable_sq
    · rw [integrable_map_measure (by fun_prop) m]
      exact hy.integrable_sq
  · unfold pearsonRhoSq covarianceXY varianceX varianceY meanX meanY
    rw [integral_map m (by fun_prop), integral_map m (by fun_prop),
      integral_map m (by fun_prop), integral_map m (by fun_prop), integral_map m (by fun_prop)]
    rw [div_pow,Real.sq_sqrt (mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)),
       variance_eq_integral mx.aemeasurable,variance_eq_integral my.aemeasurable]
    rfl

theorem measurableW (hw : ∀ z, 0 < w z) (iw : Integrable w) :
    ∃ w' : ℝ × ℝ → ℝ, Measurable w' ∧ (∀ z, 0 < w' z) ∧ Integrable w' ∧ w =ᵐ[volume] w' := by
  have g := iw.aestronglyMeasurable
  let v := g.mk w
  have mv : Measurable v := g.stronglyMeasurable_mk.measurable
  let w' := fun z => if 0 < v z then v z else 1
  have eq : w =ᵐ[volume] w' := by
    filter_upwards [g.ae_eq_mk] with z hz
    have eq : w z = v z := hz
    simp [w', ← eq, hw z]
  refine ⟨w',Measurable.ite (measurableSet_lt measurable_const mv) mv measurable_const,
    ?_,iw.congr eq,eq⟩
  intro z
  unfold w'
  split <;> linarith

theorem changeW (X Y : Ω → ℝ) (μ : Measure Ω) (e : ℝ) {w' : ℝ × ℝ → ℝ}
    (ew : w =ᵐ[volume] w') : epsV μ X Y w e = epsV μ X Y w' e := by
  apply integral_congr_ae
  filter_upwards [ew] with z hz
  rw [hz]

noncomputable def ratioW (μ : Measure Ω) (X Y : Ω → ℝ) (w : ℝ × ℝ → ℝ) (e : ℝ) :=
  epsV μ X Y w e / Real.sqrt (epsV μ X X w e * epsV μ Y Y w e)
noncomputable def limitW (μ : Measure Ω) (X Y : Ω → ℝ) :=
  (covariance X Y μ / Real.sqrt (variance X μ * variance Y μ))^2

theorem measurableLimitW (r : Audit.A10234.claim_16)
    (mx : Measurable X) (my : Measurable Y) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (mw : Measurable w) (hw : ∀ z, 0 < w z) (iw : Integrable w) :
    Tendsto (ratioW μ X Y w) (𝓝[>] 0) (𝓝 (limitW μ X Y)) := by
  by_cases e : 0 < variance X μ * variance Y μ
  · have hx' : (∫ u, cprod μ X X u ∂μ) = variance X μ := covariance_self mx.aemeasurable
    have hy' : (∫ u, cprod μ Y Y u ∂μ) = variance Y μ := covariance_self my.aemeasurable
    rw [←hx',←hy'] at e
    have t := (r Ω μ inferInstance X Y mx my hx hy w mw hw iw e).2.1
    rw [hx',hy'] at t
    exact t
  · have b := le_antisymm (le_of_not_gt e) (mul_nonneg (variance_nonneg X μ) (variance_nonneg Y μ))
    have zr (t : ℝ) : epsV μ X X w t * epsV μ Y Y w t = 0 := by
      rcases mul_eq_zero.mp b with z|z
      · rw [zeroDiagW mx hx z,zero_mul]
      · rw [zeroDiagW my hy z,mul_zero]
    have fe : ratioW μ X Y w = fun _ => 0 := by funext e; simp [ratioW,zr e]
    rw [fe]
    simp only [limitW,b,Real.sqrt_zero,div_zero,zero_pow (by decide : 2 ≠ 0)]
    exact tendsto_const_nhds

omit [IsProbabilityMeasure μ] in
theorem transferW (mx : Measurable X) (my : Measurable Y) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (w : ℝ × ℝ → ℝ) :
    Tendsto (fun ε => distanceCovSq (lawW μ X Y) w ε /
      Real.sqrt (distanceVarSq (marginalX (lawW μ X Y)) w ε *
        distanceVarSq (marginalY (lawW μ X Y)) w ε)) (𝓝[>] 0)
      (𝓝 (pearsonRhoSq (lawW μ X Y))) ↔
    Tendsto (ratioW μ X Y w) (𝓝[>] 0) (𝓝 (limitW μ X Y)) := by
  rw [(momentsW mx my hx hy).2,(marginalW mx my).1,(marginalW mx my).2]
  simp_rw [varW mx,varW my,covW mx my]
  rfl

theorem solution : Audit.A10234.claim_16 ↔ Audit.A10234s16.claim_1 := by
  constructor
  · intro h ν prob hv w hw iw
    have hx : MemLp (fun z : ℝ × ℝ => z.1) 2 ν :=
      (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).mpr hv.1
    have hy : MemLp (fun z : ℝ × ℝ => z.2) 2 ν :=
      (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr hv.2
    obtain ⟨v,mv,pv,iv,ev⟩ := measurableW hw iw
    have b := measurableLimitW h measurable_fst measurable_snd hx hy mv pv iv
    have he : ratioW ν Prod.fst Prod.snd w = ratioW ν Prod.fst Prod.snd v := by
      funext t
      unfold ratioW
      rw [changeW _ _ _ _ ev,changeW _ _ _ _ ev,changeW _ _ _ _ ev]
    rw [←he] at b
    have g := (transferW measurable_fst measurable_snd hx hy w).mpr b
    have hf : lawW ν Prod.fst Prod.snd = ν := Measure.map_id
    rw [hf] at g
    exact g
  · intro h Ω m μ prob X Y mx my hx hy w mw hw iw a b c D F pos
    have ex : a = variance X μ := covariance_self mx.aemeasurable
    have ey : b = variance Y μ := covariance_self my.aemeasurable
    have ec : c = covariance X Y μ := rfl
    have vt := h (lawW μ X Y) ⟨by rw [lawW, Measure.map_apply (mx.prodMk my) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      (momentsW mx my hx hy).1 w hw iw
    have t : Tendsto F (𝓝[>] 0) (𝓝 ((c/Real.sqrt (a*b))^2)) := by
      rw [ex,ey,ec]
      exact (transferW mx my hx hy w).mp vt
    refine ⟨?_,t,?_⟩
    · intro e he
      rw [ex,ey] at pos
      have ax := pos_of_mul_pos_left pos (variance_nonneg _ _)
      have ay := pos_of_mul_pos_right pos (variance_nonneg _ _)
      exact mul_pos (posDiagW mx hx ax hw iw he) (posDiagW my hy ay hw iw he)
    · intro hz _ η hη
      rw [hz,zero_div,zero_pow (by decide : 2 ≠ 0)] at t
      have r : Tendsto (fun e => Real.sqrt (F e)) (𝓝[>] 0) (𝓝 0) := by
        simpa using t.sqrt
      have gp : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
      exact ((gp.and
        ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e < η from (eventually_lt_nhds hη).filter_mono
          nhdsWithin_le_nhds).and (r.eventually (gt_mem_nhds hη))))).exists

end Sub.S11228
