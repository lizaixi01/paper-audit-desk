import Mathlib
import Audit.A4535

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7964

open Audit.A4535 MeasureTheory ProbabilityTheory Finset Real
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {x : Ω → Vec d} {ξ : Ω → ℝ} {σ : ℝ}

theorem radIntegral (f : ℝ → ℝ) :
    (∫ y, f y ∂rademacherLaw) = (f (-1) + f 1)/2 := by
  rw [rademacherLaw,integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  ring

theorem radMeas {Y : Ω → ℝ} (h : μ.map Y = rademacherLaw) : AEMeasurable Y μ := by
  by_contra notMeas
  rw [Measure.map_of_not_aemeasurable_of_ne_zero notMeas (NeZero.ne μ)] at h
  obtain ⟨z,hz⟩ : ∃ z, Measure.dirac z = rademacherLaw := ⟨_,h⟩
  have first := radIntegral id
  have second := radIntegral (fun x => x^2)
  rw [←hz,integral_dirac] at first second
  norm_num at first second
  simp [first] at second

theorem radSigns {Y : Ω → ℝ} (h : μ.map Y = rademacherLaw) :
    ∀ᵐ ω ∂μ, Y ω = -1 ∨ Y ω = 1 := by
  apply (ae_map_iff (radMeas h) (p:=fun y => y = -1 ∨ y = 1)
    (by exact (measurableSet_singleton (-1:ℝ)).union (measurableSet_singleton 1))).mp
  rw [h,ae_iff,rademacherLaw,Measure.smul_apply,Measure.add_apply]
  simp

noncomputable def term (w : Vec d) (k : Fin d) (s t : ℝ) (i : Fin d) (y : ℝ) :=
  if i=k then (if y=s then (1:ℝ) else 0) else exp (t*s*(y*w i))

theorem termMeas (w : Vec d) (k : Fin d) (s t : ℝ) (i : Fin d) :
    Measurable (term w k s t i) := by
  unfold term
  by_cases e : i=k
  · simp only [e,ite_true]
    exact Measurable.ite (measurableSet_singleton s) measurable_const measurable_const
  · simp only [ite_eq_right e];fun_prop

theorem termAvg (w : Vec d) (k : Fin d) {s : ℝ} (hs : s=1 ∨ s= -1) (t : ℝ) (i : Fin d)
    (law : μ.map (fun ω => x ω i) = rademacherLaw) :
    (∫ ω, term w k s t i (x ω i) ∂μ) = if i=k then (1:ℝ)/2 else cosh (t*w i) := by
  rw [←integral_map (radMeas law) (termMeas _ _ _ _ _).aestronglyMeasurable,law,radIntegral]
  by_cases e : i=k <;> rcases hs with rfl|rfl <;>
    norm_num [term,e,Real.cosh_eq,mul_assoc,add_comm]

noncomputable def part (x : Ω → Vec d) (ξ : Ω → ℝ) (w : Vec d) (k : Fin d) (s t : ℝ) :=
  fun ω => exp ((-t*s)*ξ ω) * ∏ i, term w k s t i (x ω i)

theorem partIntegral (law : RegressionRademacher μ x ξ σ) (hξ : AEMeasurable ξ μ)
    (w : Vec d) (k : Fin d) {s : ℝ} (hs : s=1 ∨ s= -1) (t : ℝ) :
    (∫ ω, part x ξ w k s t ω ∂μ) =
      exp (σ^2*t^2/2) * ((1/2:ℝ)* ∏ i ∈ univ.erase k, cosh (t*w i)) := by
  obtain ⟨coord,ind,noise,both⟩ := law
  have mx := fun i => radMeas (coord i)
  let f := fun z => exp ((-t*s)*z)
  let g := fun z : Vec d => ∏ i, term w k s t i (z i)
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by
    apply Finset.measurable_fun_prod
    exact fun i _ => (termMeas _ _ _ _ _).comp (measurable_pi_apply i)
  have a := both.integral_fun_comp_mul_comp (f:=f) (g:=g) hξ (aemeasurable_pi_iff.mpr mx)
    mf.aestronglyMeasurable mg.aestronglyMeasurable
  refine a.trans ?_
  have hn : (∫ ω, f (ξ ω) ∂μ) = exp (σ^2*t^2/2) := by
    have actual : HasLaw ξ (gaussianReal 0 ⟨σ^2,sq_nonneg σ⟩) μ := ⟨hξ,noise⟩
    change mgf ξ μ _ = _
    rw [mgf_gaussianReal actual]
    rcases hs with rfl|rfl <;> simp <;> exact Or.inl rfl
  rw [hn]
  congr 1
  unfold g
  rw [ind.integral_fun_prod_comp mx (fun i => (termMeas w k s t i).aestronglyMeasurable)]
  simp_rw [fun i => termAvg w k hs t i (coord i)]
  rw [←mul_prod_erase _ _ (mem_univ k),ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun _ hi => ite_eq_right (mem_erase.mp hi).1

theorem activePart (w y : Vec d) (k : Fin d) (t : ℝ) :
    (∏ i, term w k (y k) t i (y i)) =
      exp (t*y k * (vdot y w - y k*w k)) := by
  rw [←mul_prod_erase _ _ (mem_univ k),term,ite_eq_left rfl,ite_eq_left rfl,one_mul,
    vdot,←add_sum_erase univ _ (mem_univ k),add_sub_cancel_left,mul_sum,Real.exp_sum]
  exact prod_congr rfl fun i hi => by rw [term,ite_eq_right (mem_erase.mp hi).1]

theorem otherPart (w y : Vec d) (k : Fin d) (t : ℝ) {s : ℝ} (ne : y k ≠ s) :
    (∏ i, term w k s t i (y i)) = 0 :=
  prod_eq_zero (mem_univ k) (by simp [term,ne])

theorem partEq (w : Vec d) (k : Fin d) (t : ℝ) (ω : Ω)
    (sg : x ω k = -1 ∨ x ω k = 1) :
    exp (t*(x ω k * (vdot (x ω) w - ξ ω) - w k)) =
      part x ξ w k 1 t ω + part x ξ w k (-1) t ω := by
  have good := activePart w (x ω) k t
  unfold part
  rcases sg with e|e
  · rw [otherPart _ _ _ _ (show x ω k ≠ 1 by linarith),mul_zero,zero_add]
    rw [e] at good
    rw [good,←Real.exp_add,e];congr 1;ring
  · rw [otherPart _ _ _ _ (show x ω k ≠ -1 by linarith),mul_zero,add_zero]
    rw [e] at good
    rw [good,←Real.exp_add,e];congr 1;ring

noncomputable def fluct (x : Ω → Vec d) (ξ : Ω → ℝ) (w : Vec d) (k : Fin d) :=
  fun ω => x ω k * (vdot (x ω) w - ξ ω) - w k

theorem mgfFluct (law : RegressionRademacher μ x ξ σ) (hξ : AEMeasurable ξ μ)
    (w : Vec d) (k : Fin d) (t : ℝ) :
    mgf (fluct x ξ w k) μ t =
      exp (σ^2*t^2/2) * ∏ i ∈ univ.erase k, cosh (t*w i) := by
  have h {s : ℝ} (hs : s=1 ∨ s= -1) : Integrable (part x ξ w k s t) μ := by
    by_contra no
    have pos : 0 < ∫ ω, part x ξ w k s t ω ∂μ := by
      rw [partIntegral law hξ w k hs t]
      exact mul_pos (exp_pos _) (mul_pos (by norm_num) (prod_pos fun _ _ => cosh_pos _))
    rw [integral_undef no] at pos
    exact lt_irrefl _ pos
  rw [mgf]
  refine (integral_congr_ae (Filter.Eventually.mono (radSigns (law.1 k))
    (fun ω e => partEq (x:=x) (ξ:=ξ) w k t ω e))).trans ?_
  rw [integral_add (h (Or.inl rfl)) (h (Or.inr rfl)),
    partIntegral law hξ w k (Or.inl rfl),partIntegral law hξ w k (Or.inr rfl)]
  ring

theorem evenCentered {Y : Ω → ℝ}
    (pos : ∀ t, 0 < mgf Y μ t) (sym : ∀ t, mgf Y μ (-t) = mgf Y μ t) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = 0 := by
  have domain : integrableExpSet Y μ = Set.univ :=
    Set.eq_univ_of_forall (fun t => mgf_pos_iff.mp (pos t))
  have h : 0 ∈ interior (integrableExpSet Y μ) := by simp [domain]
  refine ⟨integrable_of_mem_interior_integrableExpSet h,?_⟩
  rw [←deriv_mgf_zero h]
  have d := (differentiableAt_mgf h).hasDerivAt
  have d' : HasDerivAt (mgf Y μ) (deriv (mgf Y μ) 0) (- (0:ℝ)) := by simpa using d
  have e := d'.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have f : mgf Y μ ∘ (fun t => -t) = mgf Y μ := funext sym
  change HasDerivAt (mgf Y μ ∘ (fun t => -t)) _ _ at e
  rw [f] at e
  linarith [d.unique e]

-- For genuine random variables this gives the stronger, unrestricted
-- sub-Gaussian estimate, including the zero-noise case.
theorem radFull (law : RegressionRademacher μ x ξ σ) (hξ : AEMeasurable ξ μ)
    (w : Vec d) (k : Fin d) :
    let G := fun ω => x ω k * (vdot (x ω) w - ξ ω)
    expVal μ G = w k ∧ ∀ t : ℝ,
      Integrable (fun ω => exp (t*(G ω - expVal μ G))) μ ∧
      (∫ ω, exp (t*(G ω - expVal μ G)) ∂μ) ≤ exp ((1/2:ℝ)*(σ^2+vnorm w^2)*t^2) := by
  intro G
  have pos (t : ℝ) : 0 < mgf (fluct x ξ w k) μ t := by
    rw [mgfFluct law hξ]
    exact mul_pos (exp_pos _) (prod_pos fun _ _ => cosh_pos _)
  have sym (t : ℝ) : mgf (fluct x ξ w k) μ (-t) = mgf (fluct x ξ w k) μ t := by
    simp [mgfFluct law hξ]
  obtain ⟨int,zero⟩ := evenCentered pos sym
  have mean : expVal μ G = w k := by
    have e : G = fun ω => fluct x ξ w k ω + w k := by funext ω; simp [G,fluct]
    unfold expVal
    rw [e,integral_add int (integrable_const _),zero,integral_const,probReal_univ,one_smul,zero_add]
  refine ⟨mean,fun t => ?_⟩
  rw [mean]
  refine ⟨mgf_pos_iff.mp (pos t),?_⟩
  change mgf (fluct x ξ w k) μ t ≤ _
  rw [mgfFluct law hξ]
  have h := prod_le_prod₀ (s:=univ.erase k) (fun i _ => (cosh_pos (t*w i)).le)
    (fun i _ => cosh_le_exp_half_sq (t*w i))
  apply le_trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [←Real.exp_sum,←Real.exp_add,Real.exp_le_exp,vnorm,
    Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _)),←add_sum_erase _ (fun i => w i^2) (mem_univ k)]
  simp_rw [mul_pow,←sum_div,←mul_sum]
  nlinarith [sq_nonneg (t*w k)]

-- The frozen statement specifies a map law but does not separately assume
-- measurability of ξ. At any nonzero tilt with positive integral the
-- exponential observation recovers ξ by the logarithm since x_k is ±1.
theorem recoverNoise (law : RegressionRademacher μ x ξ σ) (w : Vec d) (k : Fin d)
    {a t : ℝ} (ne : t ≠ 0)
    (int : Integrable (fun ω => exp (t*(x ω k*(vdot (x ω) w-ξ ω)-a))) μ) :
    AEMeasurable ξ μ := by
  let Y := fun ω => exp (t*(x ω k*(vdot (x ω) w-ξ ω)-a))
  let F := fun p : Vec d × ℝ => vdot p.1 w - (log p.2/t + a)/p.1 k
  have mf : Measurable F := by unfold F vdot;fun_prop
  have mx : AEMeasurable x μ := aemeasurable_pi_iff.mpr (fun i => radMeas (law.1 i))
  have my : AEMeasurable Y μ := int.aestronglyMeasurable.aemeasurable
  apply (mf.comp_aemeasurable (mx.prodMk my)).congr
  filter_upwards [radSigns (law.1 k)] with ω hw
  have nz : x ω k ≠ 0 := by rcases hw with h|h <;> rw [h] <;> norm_num
  change vdot (x ω) w - (log (Y ω)/t + a)/x ω k = ξ ω
  unfold Y
  rw [log_exp,mul_div_cancel_left₀ _ ne,sub_add_cancel,mul_div_cancel_left₀ _ nz,sub_sub_cancel]

theorem prove_claim_2 : Audit.A4535.claim_2 := by
  intro d Ω _ μ _ x ξ σ _ w wstar k _ law
  let z := w-wstar
  let G := fun ω => x ω k * (vdot (x ω) z - ξ ω)
  refine ⟨rfl,?_⟩
  intro t _
  have e : (Real.sqrt (σ^2 + vnorm z ^ 2)) ^ 2 = σ^2 + vnorm z ^ 2 :=
    sq_sqrt (by positivity)
  change mgf (fun ω => G ω - expVal μ G) μ t ≤ exp (1/2*(Real.sqrt (σ^2 + vnorm z ^ 2))^2*t^2)
  rw [e]
  by_cases zero : t = 0
  · simp [zero]
  by_contra! gt
  have int := mgf_pos_iff.mp ((exp_pos _).trans gt)
  have hm := recoverNoise law z k zero int
  exact gt.not_ge (((radFull law hm z k).2 t).2)

end Sub.S7964
