import Mathlib
import Audit.A7271

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10865

open scoped Classical
open Audit.A7271

def diskUp (w : ℂ) := 0 < w.im ∧ ‖w‖ < 1

noncomputable def jouk (w : ℂ) : ℂ := -(w + w⁻¹)

open scoped ComplexConjugate InnerProductSpace
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {d : ℕ}

abbrev Waves (V : Type) : Type := ↥(lp (fun _ : V => ℂ) 2)

def sqSum (f : V → ℂ) := Summable (fun x => ‖f x‖^2)

theorem sq_iff (f : V → ℂ) : Memℓp f 2 ↔ sqSum f := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp [sqSum]

theorem sqMember (f : Waves V) : sqSum (fun x => f x) :=
  (sq_iff _).mp (lp.memℓp f)

noncomputable def waveOf {f : V → ℂ} (hf : sqSum f) : Waves V :=
  ⟨f,(sq_iff f).mpr hf⟩

noncomputable def edgesOf (G : SimpleGraph V) (a : V → ℝ) (p : V × V) : ℝ :=
  if G.Adj p.1 p.2 then a p.1 else 0

theorem adjacentConst (hg : bounded G d) (a : V → ℝ) (x : V) :
    (∑' y : V, edgesOf G a (x,y)) = (deg G x : ℝ) * a x := by
  have := (hg x).1.fintype
  have he : (fun y => edgesOf G a (x,y)) =
      (G.neighborSet x).indicator (fun _ : V => a x) := by
    ext y
    simp [edgesOf, Set.indicator]
  rw [he, ← tsum_subtype, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  simp [deg,Set.ncard]

theorem adjacentSum (hg : bounded G d) (a : V → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hs : Summable a) :
    Summable (edgesOf G a) ∧ ∑' p, edgesOf G a p ≤ (d : ℝ) * ∑' x, a x := by
  have hnon : 0 ≤ edgesOf G a := by
    intro p
    change 0 ≤ if G.Adj p.1 p.2 then a p.1 else 0
    split <;> simp [ha]
  have hbound : ∀ x : V, (∑' y, edgesOf G a (x,y)) ≤ (d : ℝ) * a x := by
    intro x
    rw [adjacentConst hg]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hg x).2) (ha x)
  have he : Summable (edgesOf G a) := by
    rw [summable_prod_of_nonneg hnon]
    refine ⟨?_,Summable.of_nonneg_of_le
      (fun x => tsum_nonneg fun y => hnon (x,y)) hbound (hs.mul_left (d : ℝ))⟩
    intro x
    apply summable_of_ne_finset_zero (s := (hg x).1.toFinset)
    intro y hy
    have hn : ¬ G.Adj x y := fun h => hy ((hg x).1.mem_toFinset.mpr h)
    simp [edgesOf,hn]
  refine ⟨he,?_⟩
  rw [he.tsum_prod, ← tsum_mul_left]
  exact he.prod.tsum_le_tsum hbound (hs.mul_left (d : ℝ))

noncomputable def walkOp (G : SimpleGraph V) (d : ℕ) (f : V → ℂ) (x : V) : ℂ :=
  (∑' y : G.neighborSet x, f y.val) / (scale d : ℂ)

theorem walkEstimate (hg : bounded G d) (f : V → ℂ) (x : V) :
    ‖walkOp G d f x‖^2 ≤
      (‖(scale d : ℂ)‖⁻¹^2 * d) * ∑' y, edgesOf G (fun i => ‖f i‖^2) (y,x) := by
  have := (hg x).1.fintype
  have h_eq : (fun y => edgesOf G (fun i => ‖f i‖^2) (y,x)) =
      (G.neighborSet x).indicator (fun y => ‖f y‖^2) := by
    ext y
    simp [edgesOf,Set.indicator, SimpleGraph.adj_comm (u := y) (v := x)]
  have hc : (Fintype.card (G.neighborSet x) : ℝ) ≤ d := by
    have h := (hg x).2
    simpa [deg,Set.ncard,Nat.card_eq_fintype_card] using
      (show (deg G x : ℝ) ≤ d by exact_mod_cast h)
  rw [walkOp,h_eq,← tsum_subtype,tsum_fintype,tsum_fintype,div_eq_inv_mul,norm_mul,
    norm_inv,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : G.neighborSet x => (1 : ℝ)) (fun y => ‖f y.val‖)
  simp only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
  calc
    _ ≤ (∑ y : G.neighborSet x, ‖f y.val‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := hcs.trans (mul_le_mul_of_nonneg_right hc (by positivity))

theorem walkSquare (hg : bounded G d) {f : V → ℂ} (hf : sqSum f) :
    sqSum (walkOp G d f) := by
  have hs := (adjacentSum hg (fun i => ‖f i‖^2) (fun _ => sq_nonneg _) hf).1
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (walkEstimate hg f)
    (hs.prod_symm.prod.mul_left _)

noncomputable def normalOp (hg : bounded G d) : Waves V →ₗ[ℂ] Waves V where
  toFun f := waveOf (walkSquare hg (sqMember f))
  map_add' f g := by
    apply lp.ext
    funext x
    have := (hg x).1.fintype
    change walkOp G d (fun y => f y + g y) x = walkOp G d f x + walkOp G d g x
    simp only [walkOp,tsum_fintype,Finset.sum_add_distrib,add_div]
  map_smul' c f := by
    apply lp.ext
    funext x
    have := (hg x).1.fintype
    change walkOp G d (fun y => c * f y) x = c * walkOp G d f x
    simp only [walkOp,tsum_fintype,← Finset.mul_sum,mul_div_assoc]

noncomputable def edgeTerm (G : SimpleGraph V) (f g : V → ℂ) (x y : V) : ℂ :=
  if G.Adj x y then f x * g y else 0

theorem productSq {f g : V → ℂ} (hf : sqSum f) (hg : sqSum g) :
    Summable (fun x => f x * g x) := by
  refine Summable.of_norm_bounded
    ((show Summable (fun x => ‖f x‖^2) from hf).add hg) (fun x => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖),sq_nonneg ‖f x‖,sq_nonneg ‖g x‖]

theorem edgeProduct (hg : bounded G d) {f g : V → ℂ} (hf : sqSum f) (hh : sqSum g) :
    Summable (Function.uncurry (edgeTerm G f g)) := by
  have a := (adjacentSum hg (fun i => ‖f i‖^2) (fun _ => sq_nonneg _) hf).1
  have b := (adjacentSum hg (fun i => ‖g i‖^2) (fun _ => sq_nonneg _) hh).1
  refine Summable.of_norm_bounded (a.add b.prod_symm) ?_
  rintro ⟨x,y⟩
  by_cases e : G.Adj x y
  · simp only [Function.uncurry_apply_pair, edgeTerm,edgesOf,Prod.swap_prod_mk,
      e, e.symm, ite_true,norm_mul]
    nlinarith [sq_nonneg (‖f x‖ - ‖g y‖),sq_nonneg ‖f x‖,sq_nonneg ‖g y‖]
  · have ne : ¬ G.Adj y x := fun h => e h.symm
    simp [Function.uncurry, edgeTerm,edgesOf,e,ne]

theorem walkBilinear (f g : V → ℂ)
    (hs : Summable (Function.uncurry (edgeTerm G f g))) (d : ℕ) :
    (∑' x, f x * walkOp G d g x) = ∑' y, g y * walkOp G d f y := by
  have step : ∀ (v w : V → ℂ) (x : V), v x * walkOp G d w x =
      (∑' y, edgeTerm G v w x y) / (scale d : ℂ) := by
    intro v w x
    rw [walkOp,tsum_subtype,← mul_div_assoc,← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro y
    simp [edgeTerm,Set.indicator,mul_ite]
  simp_rw [step,tsum_div_const]
  rw [← hs.tsum_comm]
  congr 1
  apply tsum_congr
  intro y
  apply tsum_congr
  intro x
  simp only [edgeTerm,SimpleGraph.adj_comm (u := x) (v := y),mul_comm (f x)]

theorem walkConj (G : SimpleGraph V) (d : ℕ) (f : V → ℂ) (x : V) :
    conj (walkOp G d f x) = walkOp G d (fun y => conj (f y)) x := by
  rw [walkOp,map_div₀,Complex.conj_ofReal,Complex.conj_tsum]
  rfl

theorem normalSymm (hg : bounded G d) : (normalOp hg).IsSymmetric := by
  intro f g
  have hc : sqSum (fun x => conj (f x)) := by
    unfold sqSum
    simp only [Complex.norm_conj]
    exact sqMember f
  have he := walkBilinear _ _ (edgeProduct hg (sqMember g) hc) d
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  simp only [RCLike.inner_apply]
  change (∑' x, g x * conj (walkOp G d f x)) =
    ∑' x, walkOp G d g x * conj (f x)
  simp_rw [walkConj, mul_comm (walkOp G d g _) (conj (f _))]
  exact he

noncomputable def hilbOp (hg : bounded G d) : Waves V →L[ℂ] Waves V :=
  ⟨normalOp hg,(normalSymm hg).continuous⟩

noncomputable def shiftOp (hg : bounded G d) (z : ℂ) : Waves V →L[ℂ] Waves V :=
  hilbOp hg - algebraMap ℂ (Waves V →L[ℂ] Waves V) z

theorem shiftBijective (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) :
    Function.Bijective (shiftOp hg z) := by
  have hsa : IsSelfAdjoint (hilbOp hg) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (normalSymm hg)
  have hu : IsUnit (algebraMap ℂ (Waves V →L[ℂ] Waves V) z - hilbOp hg) := by
    by_contra h
    have he := hsa.mem_spectrum_eq_re (spectrum.mem_iff.mpr h)
    have hem := congrArg Complex.im he
    simp only [Complex.ofReal_im] at hem
    exact (ne_of_gt hz) hem
  apply ContinuousLinearMap.isUnit_iff_bijective.mp
  simpa [shiftOp,neg_sub] using hu.neg

theorem pointwiseShift (hg : bounded G d) (z : ℂ) (f : Waves V) (x : V) :
    shiftOp hg z f x = walkOp G d f x - z * f x := by
  rw [shiftOp,sub_apply,ContinuousLinearMap.algebraMap_apply,
    lp.coeFn_sub,lp.coeFn_smul]
  rfl

theorem unitRow (hg : bounded G d) {z : ℂ} (x : V) (f : Waves V) :
    shiftOp hg z f = lp.single 2 x (1 : ℂ) ↔ resolventRow G d z x f := by
  have eq : ∀ y : V, (lp.single (E := fun _ : V => ℂ) 2 x 1) y =
      if x = y then 1 else 0 := by
    intro y
    rw [lp.single_apply,Pi.single_apply]
    by_cases hy : y = x
    · subst y; simp
    · simp [hy, Ne.symm hy]
  constructor
  · intro h
    refine ⟨sqMember f,fun y => ?_⟩
    change walkOp G d f y - z * f y = _
    rw [← pointwiseShift hg,h,eq]
  · intro h
    apply lp.ext
    funext y
    rw [pointwiseShift,eq]
    exact h.2 y

theorem rowExists (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) (x : V) :
    resolventRow G d z x (green G d z x) := by
  apply Classical.epsilon_spec
  obtain ⟨u,hu⟩ := (shiftBijective hg hz).surjective (lp.single 2 x (1 : ℂ))
  exact ⟨u,(unitRow hg x u).mp hu⟩

theorem rowUnique (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) {x : V} {f : V → ℂ}
    (hf : resolventRow G d z x f) : green G d z x = f := by
  have he := rowExists hg hz x
  let u := waveOf (show sqSum (green G d z x) from he.1)
  let v := waveOf (show sqSum f from hf.1)
  have huu : u = v := (shiftBijective hg hz).injective
    (((unitRow hg x u).mpr he).trans ((unitRow hg x v).mpr hf).symm)
  exact congrArg (fun a : Waves V => (a : V → ℂ)) huu

theorem walkLinear (hg : bounded G d) (f g : V → ℂ) (a : ℂ) (x : V) :
    walkOp G d (fun y => f y - a * g y) x = walkOp G d f x - a * walkOp G d g x := by
  have := (hg x).1.fintype
  simp only [walkOp,tsum_fintype,Finset.sum_sub_distrib,← Finset.mul_sum,sub_div,mul_div_assoc]

open MeasureTheory
open Complex (I)


theorem scSupport (z : ℂ) :
    sc z = ∫ x : ℝ in Set.Icc (-2 : ℝ) 2, (semicircle x : ℂ) / (x-z) := by
  unfold sc
  symm
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hx' : 4 - x^2 ≤ 0 := by
    simp only [Set.mem_Icc] at hx
    rcases le_total x (-2) with h|h
    · nlinarith
    · have ht : 2 < x := lt_of_not_ge (fun t => hx ⟨h,t⟩)
      nlinarith
  simp [semicircle,max_eq_left hx']

theorem scCos (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    semicircle (2 * Real.cos t) = Real.sin t / Real.pi := by
  rw [Set.uIcc_of_le Real.pi_pos.le] at ht
  have h := Real.sin_nonneg_of_mem_Icc ht
  have hi : 4 - (2*Real.cos t)^2 = (2*Real.sin t)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [semicircle,hi,max_eq_right (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring_nf

theorem integrateCos (g : ℝ → ℂ) :
    (∫ t : ℝ in (0 : ℝ)..Real.pi, (2 * -Real.sin t) • g (2 * Real.cos t)) =
      -(∫ x : ℝ in Set.Icc (-2 : ℝ) 2, g x) := by
  have he := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := 0) (b := Real.pi) (f := fun t => 2*Real.cos t)
    (f' := fun t => 2 * -Real.sin t) (g := g) (by fun_prop)
    (fun t _ => (Real.hasDerivAt_cos t).const_mul 2) (by
      intro t ht
      rw [min_eq_left Real.pi_pos.le,max_eq_right Real.pi_pos.le] at ht
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ⟨ht.1.le,ht.2.le⟩)))
  simp only [Function.comp_apply,Real.cos_zero,Real.cos_pi,mul_one,mul_neg] at he
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (-2 : ℝ) ≤ 2), ← intervalIntegral.integral_symm]
  simpa only [mul_neg] using he

theorem logArcPlane {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) (hu : ‖u‖ = 1) :
    1 + w*u ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.re_le_norm (-(w*u))
  rw [Complex.neg_re,norm_neg,norm_mul,hu,mul_one] at h
  rw [Complex.add_re, Complex.one_re]
  linarith

theorem logArcNZ {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) (hu : ‖u‖ = 1) :
    1 + w*u ≠ 0 := by
  have h := logArcPlane hw u hu
  intro he
  simp [he] at h

noncomputable def arcLog (w s v : ℂ) : ℂ := Complex.log (1 + w * Complex.exp (v*s))
noncomputable def arcSlope (w s v : ℂ) : ℂ :=
  w * (Complex.exp (v*s) * s) / (1 + w * Complex.exp (v*s))

theorem arcLogDeriv (w s v : ℂ) (hw : ‖w‖ < 1) (he : ‖Complex.exp (v*s)‖ = 1) :
    HasDerivAt (arcLog w s) (arcSlope w s v) v := by
  have ht : HasDerivAt (fun x : ℂ => x*s) s v := by simpa using (hasDerivAt_id' v).mul_const s
  exact (((ht.cexp.const_mul w).const_add 1).clog (logArcPlane hw _ he))

noncomputable def arcPrimitive (w v : ℂ) : ℂ :=
  (v*w - Complex.sin v + (1-w^2)/(2*w*I) * (arcLog w I v - arcLog w (-I) v)) / (Real.pi : ℂ)

noncomputable def arcIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  (2 * (Real.sin t : ℂ)^2 / (Real.pi : ℂ)) / (2 * (Real.cos t : ℂ) - z)

theorem cosArc (t : ℝ) : (Real.cos t : ℂ) =
    (Complex.exp (t*I) + (Complex.exp (t*I))⁻¹)/2 := by
  rw [Complex.ofReal_cos, Complex.cos, ←Complex.exp_neg]
  simp [mul_comm]

theorem arcDenom {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) (t : ℝ) :
    2 * (Real.cos t : ℂ) - jouk w ≠ 0 := by
  let e := Complex.exp (t*I)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have h₁ := logArcNZ hw e he
  have h₂ := logArcNZ hw e⁻¹ (by rw [norm_inv,he,inv_one])
  have hn : e ≠ 0 := Complex.exp_ne_zero _
  intro h
  apply mul_ne_zero h₁ h₂
  calc
    _ = (2*(Real.cos t : ℂ) - jouk w)*w := by
      rw [cosArc,jouk]
      change (1+w*e)*(1+w*e⁻¹) = (2*((e+e⁻¹)/2)- -(w+w⁻¹))*w
      field_simp
      ring
    _ = 0 := by rw [h,zero_mul]

theorem arcIdentity {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) (t : ℝ) :
    (w - Complex.cos t + (1-w^2)/(2*w*I) *
      (arcSlope w I t - arcSlope w (-I) t))/(Real.pi : ℂ) = arcIntegrand (jouk w) t := by
  let e := Complex.exp (t*I)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have h₁ := logArcNZ hw e he
  have h₂ := logArcNZ hw e⁻¹ (by rw [norm_inv,he,inv_one])
  have hn : e ≠ 0 := Complex.exp_ne_zero _
  have hd := arcDenom hw h0 t
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sin t : ℂ)^2 = 1 - (Real.cos t : ℂ)^2 := by
    rw [Complex.ofReal_sin,Complex.ofReal_cos]
    exact eq_sub_of_add_eq (Complex.sin_sq_add_cos_sq _)
  rw [arcIntegrand,eq_div_iff hd, ← Complex.ofReal_cos,hs,arcSlope,arcSlope,
    mul_neg (t : ℂ) I,Complex.exp_neg,cosArc,jouk]
  change (w - (e+e⁻¹)/2 + (1-w^2)/(2*w*I) *
    (w*(e*I)/(1+w*e) - w*(e⁻¹ * -I)/(1+w*e⁻¹))) / (Real.pi : ℂ) *
    (2*((e+e⁻¹)/2) - -(w+w⁻¹)) = 2*(1-((e+e⁻¹)/2)^2)/(Real.pi : ℂ)
  have hwe : w+e ≠ 0 := by
    rw [add_comm]
    simpa [add_mul, hn] using mul_ne_zero h₂ hn
  have hew : e+w ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem primitiveDeriv {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => arcPrimitive w s) (arcIntegrand (jouk w) t) t := by
  have hl := arcLogDeriv w I (t : ℂ) hw (Complex.norm_exp_ofReal_mul_I t)
  have hr := arcLogDeriv w (-I) (t : ℂ) hw (by
    rw [mul_neg,Complex.exp_neg,norm_inv,Complex.norm_exp_ofReal_mul_I,inv_one])
  have ht : HasDerivAt (fun v : ℂ => v*w) w t :=
    by simpa using (hasDerivAt_id' (t : ℂ)).mul_const w
  rw [← arcIdentity hw h0]
  exact (((ht.sub (Complex.hasDerivAt_sin t)).add
    ((hl.sub hr).const_mul ((1-w^2)/(2*w*I)))).div_const (Real.pi : ℂ)).comp_ofReal

theorem integralAngle {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) :
    (∫ t : ℝ in (0 : ℝ)..Real.pi, arcIntegrand (jouk w) t) = w := by
  have hc : Continuous (arcIntegrand (jouk w)) := by
    have h₁ : Continuous (fun t : ℝ => 2*(Real.sin t : ℂ)^2 / (Real.pi : ℂ)) := by fun_prop
    have h₂ : Continuous (fun t : ℝ => 2*(Real.cos t : ℂ) - jouk w) := by fun_prop
    exact h₁.div h₂ (arcDenom hw h0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitiveDeriv hw h0 t) (hc.intervalIntegrable _ _)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp [arcPrimitive,arcLog,mul_neg,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]

theorem scJouk {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) : sc (jouk w) = w := by
  have h := integrateCos (fun x : ℝ => (semicircle x : ℂ)/(x - jouk w))
  rw [← scSupport] at h
  have h' : (∫ t : ℝ in (0 : ℝ)..Real.pi,
      (2 * - Real.sin t) • ((semicircle (2*Real.cos t) : ℂ) /
        (((2*Real.cos t : ℝ) : ℂ) - jouk w))) =
      ∫ t : ℝ in (0 : ℝ)..Real.pi, -arcIntegrand (jouk w) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [scCos t ht,Complex.real_smul,arcIntegrand]
    push_cast
    ring
  rw [h,intervalIntegral.integral_neg,integralAngle hw h0] at h'
  exact neg_injective h'
theorem inwardRoot (z : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ jouk w = z := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (by decide : 0 < (2 : ℕ))
  let w := (s - z)/2
  have hw : w * (w + z) = -1 := by
    unfold w
    linear_combination hs / 4
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have he : jouk w = z := by
    rw [jouk]
    field_simp
    linear_combination -hw
  rcases le_total ‖w‖ 1 with h|h
  · exact ⟨w,hn,h,he⟩
  · refine ⟨w⁻¹,inv_ne_zero hn,?_,?_⟩
    · rw [norm_inv]; exact inv_le_one_of_one_le₀ h
    · simpa [jouk,add_comm] using he

theorem pointDisk (z : ℂ) (hz : 0 < z.im) : diskUp (sc z) ∧ jouk (sc z) = z := by
  obtain ⟨w,h0,h1,he⟩ := inwardRoot z
  have hp := norm_pos_iff.mpr h0
  have hidx : z.im * ‖w‖^2 = w.im * (1 - ‖w‖^2) := by
    rw [← he,jouk,Complex.neg_im,Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
    field_simp
    ring
  have hpr : 0 < w.im * (1 - ‖w‖^2) := by rw [← hidx]; positivity
  have hn : 0 ≤ 1 - ‖w‖^2 := by nlinarith
  have hm : 0 < w.im := pos_of_mul_pos_left hpr hn
  have ht : ‖w‖ < 1 := lt_of_le_of_ne h1 (by intro hh; rw [hh] at hpr; norm_num at hpr)
  have hsc : sc z = w := by rw [← he]; exact scJouk ht h0
  rw [hsc]
  exact ⟨⟨hm,ht⟩,he⟩

theorem scNZ {z : ℂ} (hz : 0 < z.im) : sc z ≠ 0 := by
  have him := (pointDisk z hz).1.1
  intro h
  simp [h] at him

theorem scQuadratic {z : ℂ} (hz : 0 < z.im) : sc z ^ 2 + z * sc z + 1 = 0 := by
  have h := (pointDisk z hz).2
  have hn := scNZ hz
  rw [jouk] at h
  field_simp at h
  linear_combination -h

theorem realScalarOut {d : ℕ} (hd : 3 ≤ d) :
    1 < scale d ∧ (scale d)^2 = (d : ℝ)-1 ∧ 2 < (d : ℝ)/scale d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 < scale d := by
    exact Real.sqrt_one ▸ (Real.sqrt_lt_sqrt zero_le_one (show (1 : ℝ) < (d : ℝ)-1 by linarith))
  have h2 : (scale d)^2 = (d : ℝ)-1 := Real.sq_sqrt (by linarith)
  refine ⟨h1,h2,?_⟩
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [sq_pos_of_ne_zero (by linarith : scale d - 1 ≠ 0)]

theorem realBranch {d : ℕ} (hd : 3 ≤ d) :
    let s := (scale d : ℂ)
    sc ((d : ℂ)/s) = -s⁻¹ ∧ sc (-((d : ℂ)/s)) = s⁻¹ := by
  obtain ⟨h1,h2,_⟩ := realScalarOut hd
  have hp : 0 < scale d := by linarith
  have hn : (scale d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have ht : ‖(scale d : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact inv_lt_one_of_one_lt₀ h1
  have hc : (scale d : ℂ)^2 = (d : ℂ)-1 := by exact_mod_cast h2
  have h₁ := scJouk (w := -(scale d : ℂ)⁻¹) (by simpa using ht) (neg_ne_zero.mpr (inv_ne_zero hn))
  have h₂ := scJouk ht (inv_ne_zero hn)
  have hplus : jouk (-(scale d : ℂ)⁻¹) = d/(scale d : ℂ) := by
    simp only [jouk,inv_neg,inv_inv,← neg_add,neg_neg]
    field_simp
    linear_combination hc
  have hminus : jouk (scale d : ℂ)⁻¹ = -(d/(scale d : ℂ)) := by
    rw [← hplus]
    simp [jouk,add_comm]
  rw [hplus] at h₁
  rw [hminus] at h₂
  exact ⟨h₁,h₂⟩
noncomputable def scTerm (z : ℂ) (x : ℝ) := (semicircle x : ℂ) / ((x : ℂ)-z)
noncomputable def kmTerm (d : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  ((semicircle x / (1 + 1 / ((d : ℝ) - 1) - x^2 / d) : ℝ) : ℂ) / ((x : ℂ) - z)

theorem complexNotReal {z : ℂ} (hz : 0 < z.im) (x : ℝ) : (x : ℂ) - z ≠ 0 := by
  intro e
  rw [← sub_eq_zero.mp e] at hz
  simp at hz

theorem scContinuous {z : ℂ} (h : ∀ x ∈ Set.Icc (-2 : ℝ) 2, (x : ℂ) - z ≠ 0) :
    IntegrableOn (scTerm z) (Set.Icc (-2 : ℝ) 2) := by
  have hc : Continuous (fun x => (semicircle x : ℂ)) := by unfold semicircle; fun_prop
  have hv : Continuous (fun x : ℝ => (x : ℂ)-z) := by fun_prop
  exact (hc.continuousOn.div hv.continuousOn h).integrableOn_Icc

theorem ratioSquare {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℂ) / (scale d : ℂ))^2 = (d : ℂ)^2 / ((d : ℂ)-1) := by
  have h := (realScalarOut hd).2.1
  have hc : (scale d : ℂ)^2 = (d : ℂ)-1 := by exact_mod_cast h
  rw [div_pow,hc]

theorem outsideBand {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    (x : ℂ) - (d : ℂ) / (scale d : ℂ) ≠ 0 ∧ (x : ℂ) - -(d : ℂ) / (scale d : ℂ) ≠ 0 := by
  have h := (realScalarOut hd).2.2
  obtain ⟨hx1,hx2⟩ := hx
  have h1 : (x : ℝ) - d/scale d ≠ 0 := by linarith
  have h2 : (x : ℝ) - -(d : ℝ)/scale d ≠ 0 := by rw [neg_div]; linarith
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

theorem decomposeScalar (A D X Z m : ℂ) (hD : D ≠ 0) (hA : A ≠ 0)
    (hX : X - Z ≠ 0) (hm : X - A ≠ 0) (hp : X - -A ≠ 0) :
    (A^2-Z^2) * ((m / ((A^2-X^2)/D))/(X-Z)) =
    D*(m/(X-Z)) - D*(A+Z)/(2*A)*(m/(X-A)) - D*(A-Z)/(2*A)*(m/(X- -A)) := by
  have hm' : A-X ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hm))
  have hp' : A+X ≠ 0 := by rw [add_comm,← sub_neg_eq_add]; exact hp
  rw [sq_sub_sq A X]
  field_simp
  ring

theorem measureRelation {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    ((d : ℂ)^2 / ((d : ℂ)-1) - z^2) * km d z = (d : ℂ) * sc z + z := by
  let D : ℂ := d
  let s : ℂ := scale d
  let a := D / s
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : D ≠ 0 := by unfold D; exact_mod_cast (show d ≠ 0 by omega)
  have hD' : D-1 ≠ 0 := by
    unfold D
    exact_mod_cast (show (d : ℝ) - 1 ≠ 0 by linarith)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_trans zero_lt_one (realScalarOut hd).1))
  have ha : a ≠ 0 := div_ne_zero hD hs
  have h₁ : ∀ x ∈ Set.Icc (-2 : ℝ) 2, (x : ℂ)-a ≠ 0 :=
    fun _ h => (outsideBand hd h).1
  have h₂ : ∀ x ∈ Set.Icc (-2 : ℝ) 2, (x : ℂ)- -a ≠ 0 := by
    intro x h
    unfold a
    rw [← neg_div]
    exact (outsideBand hd h).2
  have h₃ : ∀ x ∈ Set.Icc (-2 : ℝ) 2, (x : ℂ)-z ≠ 0 := fun x _ => complexNotReal hz x
  let c₁ := D*(a+z)/(2*a)
  let c₂ := D*(a-z)/(2*a)
  have h := MeasureTheory.setIntegral_congr_fun (μ := volume) (f := fun x => (a^2-z^2)*kmTerm d z x)
    (g := fun x => D * scTerm z x - c₁ * scTerm a x - c₂ * scTerm (-a) x)
    (s := Set.Icc (-2 : ℝ) 2) measurableSet_Icc (by
      intro x hx
      dsimp only [kmTerm,scTerm,c₁,c₂]
      push_cast
      have hden : 1 + 1 / (D-1) - (x : ℂ)^2 / D = (a^2-(x : ℂ)^2)/D := by
        rw [show a^2 = D^2/(D-1) from ratioSquare hd]
        field_simp
        ring
      change (a^2-z^2) * ((semicircle x : ℂ)/(1 + 1/(D-1) - (x : ℂ)^2/D)/(x-z)) = _
      rw [hden]
      exact decomposeScalar a D x z _ hD ha (h₃ x hx) (h₁ x hx) (h₂ x hx))
  have hi := (scContinuous h₃).integrable.const_mul D
  have hj := (scContinuous h₁).integrable.const_mul c₁
  have hk := (scContinuous h₂).integrable.const_mul c₂
  rw [integral_const_mul,integral_sub (f := fun x => D*scTerm z x - c₁*scTerm a x) (hi.sub hj) hk,integral_sub hi hj,
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  have hsc : ∀ b : ℂ, (∫ x : ℝ in Set.Icc (-2 : ℝ) 2,scTerm b x) = sc b := fun b => (scSupport b).symm
  rw [hsc,hsc,hsc] at h
  rw [← ratioSquare hd]
  change (a^2-z^2) * (∫ x : ℝ in Set.Icc (-2 : ℝ) 2, kmTerm d z x) = D * sc z + z
  have haa : sc a = -s⁻¹ := (realBranch hd).1
  have hab : sc (-a) = s⁻¹ := (realBranch hd).2
  rw [h,haa,hab]
  change D * sc z - c₁ * (-s⁻¹) - c₂ * s⁻¹ = _
  unfold c₁ c₂ a
  field_simp
  ring

theorem squareGapNZ {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    (t : ℂ)^2 - z^2 ≠ 0 := by
  have h : (t : ℂ) + z ≠ 0 := by
    intro e
    have hh := congrArg Complex.im e
    simp only [Complex.add_im,Complex.ofReal_im,Complex.zero_im,zero_add] at hh
    exact hz.ne' hh
  rw [sq_sub_sq]
  exact mul_ne_zero h (complexNotReal hz t)

theorem kmSCmul {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    km d z * (1 - sc z ^ 2 / ((d : ℂ)-1)) = sc z := by
  let D := (d : ℂ)
  let w := sc z
  have ht : D - 1 ≠ 0 := sub_ne_zero.mpr (by unfold D; exact_mod_cast (show d ≠ 1 by omega))
  have hn : D^2/(D-1) - z^2 ≠ 0 := by
    rw [show D^2/(D-1) = ((d : ℂ) / (scale d : ℂ))^2 from (ratioSquare hd).symm]
    exact_mod_cast squareGapNZ hz (d / scale d)
  have he : (D^2/(D-1) - z^2) * km d z = D * w + z := measureRelation hd hz
  apply mul_left_cancel₀ hn
  rw [← mul_assoc,he]
  change (D*w + z) * (1 - w^2 / (D-1)) = (D^2/(D-1)-z^2)*w
  have hp : w^2 + z*w + 1 = 0 := scQuadratic hz
  field_simp
  linear_combination ((D-1)*z-D*w) * hp

theorem kmSC {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    km d z = sc z / (1 - sc z^2 / ((d : ℂ)-1)) := by
  have h := kmSCmul hd hz
  have hn : 1 - sc z^2 / ((d : ℂ)-1) ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at h
    exact scNZ hz h.symm
  exact (eq_div_iff hn).mpr h

theorem kmResolvent {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    (z + (d : ℂ)/((d : ℂ)-1) * sc z) * km d z = -1 := by
  have h := kmSCmul hd hz
  have hne : (d : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  have ha := scQuadratic hz
  apply mul_left_cancel₀ (scNZ hz)
  field_simp at h ⊢
  linear_combination ((d : ℂ)-1)*km d z * ha - h

theorem scInverse {z : ℂ} (hz : 0 < z.im) :
    z + sc z = -(sc z)⁻¹ := by
  have h := (pointDisk z hz).2
  rw [jouk] at h
  linear_combination -h

open SimpleGraph

noncomputable def down (d : ℕ) (z : ℂ) : ℂ := -sc z / (scale d : ℂ)

theorem slimRatio {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    ((d - 1 : ℕ) : ℝ) * ‖down d z‖^2 < 1 := by
  have hs := (realScalarOut hd).1
  have hp : 0 < scale d := by linarith
  rw [down,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow,
    Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,← (realScalarOut hd).2.1]
  have hu := (pointDisk z hz).1.2
  rw [mul_div_cancel₀ _ (by positivity : (scale d)^2 ≠ 0)]
  nlinarith [norm_nonneg (sc z)]

theorem downEquation (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    1 + ((d : ℂ)-1) * down d z ^ 2 = z * (scale d : ℂ) * down d z := by
  have hs : (scale d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_trans zero_lt_one (realScalarOut hd).1))
  have h2 : (scale d : ℂ) ^ 2 = (d : ℂ)-1 := by exact_mod_cast (realScalarOut hd).2.1
  rw [← h2,down,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hs),mul_assoc,mul_div_cancel₀ _ hs]
  linear_combination scQuadratic hz

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {d k : ℕ} {a x y b : V}

theorem oneLevelUp (hc : G.Connected) (he : G.dist x y = k+1) :
    ∃ v, G.Adj y v ∧ G.dist x v = k := by
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist y x
  rw [SimpleGraph.dist_comm,he] at hq
  cases q with
  | nil => simp at hq
  | @cons _ v _ h p =>
    rw [SimpleGraph.Walk.length_cons] at hq
    have hv := SimpleGraph.dist_le p
    rw [SimpleGraph.dist_comm] at hv
    have hh := h.diff_dist_adj (u := x)
    exact ⟨v,h,by omega⟩

theorem parentUnique (hg : G.IsTree) (he : G.dist x y = k+1)
    (ha : G.Adj y a) (hb : G.Adj y b) (h1 : G.dist x a = k) (h2 : G.dist x b = k) : a = b := by
  obtain ⟨p,hp⟩ := hg.connected.exists_walk_length_eq_dist a x
  obtain ⟨q,hq⟩ := hg.connected.exists_walk_length_eq_dist b x
  have hh : (Walk.cons ha p).IsPath := by
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_cons,hp,SimpleGraph.dist_comm (u := a),h1,SimpleGraph.dist_comm,he]
  have hi : (Walk.cons hb q).IsPath := by
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_cons,hq,SimpleGraph.dist_comm (u := b),h2,SimpleGraph.dist_comm,he]
  have eq := (hg.existsUnique_path y x).unique hh hi
  simpa using congrArg SimpleGraph.Walk.snd eq

theorem forwardChild (hg : G.IsTree) (he : G.dist x y = k+1) (ha : G.Adj y a)
    (h1 : G.dist x a = k) (hb : G.Adj y b) (hne : b ≠ a) :
    G.dist x b = k+2 := by
  have h := hb.diff_dist_adj (u := x)
  have hh := hg.dist_ne_of_adj x hb
  have hd : G.dist x b ≠ k := fun eq => hne (parentUnique hg he hb ha eq h1)
  omega

def shell (G : SimpleGraph V) (x : V) (k : ℕ) := {v | G.dist x v = k}

theorem shellStep (hc : G.Connected) (hb : bounded G d) (x : V) (k : ℕ)
    (h : (shell G x (k+1)).Finite) :
    (shell G x (k+2)).Finite ∧
      (shell G x (k+2)).ncard ≤ (shell G x (k+1)).ncard * (d-1) := by
  let S := shell G x (k+1)
  let f := fun v => G.neighborSet v ∩ shell G x (k+2)
  have hi : shell G x (k+2) ⊆ ⋃ v ∈ S, f v := by
    intro y hy
    obtain ⟨v,hv,he⟩ := oneLevelUp hc (show G.dist x y = k+1+1 from hy)
    exact Set.mem_iUnion₂.mpr ⟨v,he,hv.symm,hy⟩
  have hf : (⋃ v ∈ S, f v).Finite := h.biUnion (fun v _ => (hb v).1.inter_of_left _)
  refine ⟨hf.subset hi,(Set.ncard_le_ncard hi hf).trans ?_⟩
  have hsum := h.ncard_biUnion_le f
  rw [finsum_mem_eq_finite_toFinset_sum _ h] at hsum
  refine hsum.trans ?_
  calc
    _ ≤ ∑ _v ∈ h.toFinset, (d-1) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨a,ha,he⟩ := oneLevelUp hc (show G.dist x v = k+1 from h.mem_toFinset.mp hv)
      have hs : f v ⊆ G.neighborSet v \ {a} := by
        rintro y ⟨hy,h'⟩
        refine ⟨hy,?_⟩
        rintro rfl
        have : G.dist x y = k+2 := h'
        omega
      apply le_trans (Set.ncard_le_ncard hs ((hb v).1.sdiff))
      rw [Set.ncard_sdiff_singleton_of_mem (show a ∈ G.neighborSet v from ha)]
      exact Nat.sub_le_sub_right (hb v).2 _
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card _ h]

theorem shellSize (hc : G.Connected) (hb : bounded G d) (x : V) (k : ℕ) :
    (shell G x (k+1)).Finite ∧ (shell G x (k+1)).ncard ≤ d*(d-1)^k := by
  induction k with
  | zero =>
    have h : shell G x 1 = G.neighborSet x := Set.ext (fun y => SimpleGraph.dist_eq_one_iff_adj)
    simp only [zero_add,h,pow_zero,mul_one]
    exact hb x
  | succ k ih =>
    obtain ⟨h,c⟩ := shellStep hc hb x k ih.1
    rw [pow_succ,← mul_assoc]
    exact ⟨h,c.trans (Nat.mul_le_mul_right _ ih.2)⟩

theorem shellFinite (hc : G.Connected) (hb : bounded G d) (x : V) (k : ℕ) :
    (shell G x k).Finite := by
  cases k with
  | zero =>
    have he : shell G x 0 = {x} := by
      ext v
      simp [shell,hc.dist_eq_zero_iff,eq_comm]
    rw [he]
    exact Set.finite_singleton _
  | succ k => exact (shellSize hc hb x k).1

theorem shellSummable (hc : G.Connected) (hb : bounded G d) (x : V) (q : ℝ)
    (hq : 0 ≤ q) (hr : ((d-1 : ℕ) : ℝ)*q < 1) :
    Summable (fun y => q ^ G.dist x y) := by
  rw [← (Equiv.sigmaFiberEquiv (G.dist x)).summable_iff]
  have he : ((fun y => q ^ G.dist x y) ∘ (Equiv.sigmaFiberEquiv (G.dist x))) =
      (fun y : Σ i, {v // G.dist x v = i} => q ^ y.1) := by
    funext y
    exact congrArg (q ^ ·) y.2.property
  rw [he, summable_sigma_of_nonneg (by intro; positivity)]
  constructor
  · intro i
    have : Fintype {v // G.dist x v = i} := (shellFinite hc hb x i).fintype
    exact (hasSum_fintype _).summable
  · apply (summable_nat_add_iff 1).mp
    have hg := (summable_geometric_of_lt_one (by positivity) hr).mul_left ((d : ℝ)*q)
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => by positivity) ?_ hg
    intro i
    have : Fintype {v // G.dist x v = i+1} := (shellFinite hc hb x (i+1)).fintype
    change (∑' _b : {v // G.dist x v = i+1}, q^(i+1)) ≤ _
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
    change ((Nat.card (shell G x (i+1))) : ℝ) * q ^ (i+1) ≤ _
    rw [Nat.card_coe_set_eq]
    have hb' := (shellSize hc hb x i).2
    calc
      _ ≤ ((d*(d-1)^i : ℕ) : ℝ) * q^(i+1) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb') (by positivity)
      _ = _ := by rw [Nat.cast_mul,Nat.cast_pow,mul_pow,pow_succ];ring
noncomputable def pathKernel (G : SimpleGraph V) (d : ℕ) (z : ℂ) (x y : V) : ℂ :=
  km d z * down d z ^ G.dist x y

theorem potentialSquare (ht : G.IsTree) (hb : bounded G d) (hd : 3 ≤ d)
    {z : ℂ} (hz : 0 < z.im) (x : V) : sqSum (pathKernel G d z x) := by
  have h := shellSummable ht.connected hb x _ (sq_nonneg ‖down d z‖) (slimRatio hd hz)
  apply (h.mul_left (‖km d z‖^2)).congr
  intro i
  rw [pathKernel,norm_mul,norm_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 2]

theorem scaleComplex {d : ℕ} (hd : 3 ≤ d) :
    (scale d : ℂ) ≠ 0 ∧ (scale d : ℂ)^2 = (d : ℂ)-1 :=
  ⟨Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (realScalarOut hd).1)),
    by exact_mod_cast (realScalarOut hd).2.1⟩

theorem diagonalEquation {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    (d : ℂ)*km d z * down d z / (scale d : ℂ) - z * km d z = 1 := by
  have hs := scaleComplex hd
  have h := kmResolvent hd hz
  rw [← hs.2] at h
  rw [down]
  have hn := hs.1
  field_simp at h ⊢
  linear_combination -h

theorem sphereValues (ht : G.IsTree) (hb : bounded G d)
    (z : ℂ) (he : G.dist x y = k + 1) :
    (∑' v : G.neighborSet y, pathKernel G d z x v.val) =
      km d z * down d z ^ k +
        ((deg G y : ℂ)-1) * (km d z * down d z ^ (k+2)) := by
  have := (hb y).1.fintype
  obtain ⟨a,ha,hk⟩ := oneLevelUp ht.connected he
  let e : G.neighborSet y := ⟨a,ha⟩
  have hm : e ∈ (Finset.univ : Finset (G.neighborSet y)) := Finset.mem_univ _
  rw [tsum_fintype,← Finset.add_sum_erase _ _ hm]
  congr 1
  · exact congrArg (fun m => km d z * down d z ^ m) hk
  · have hdg : 1 ≤ Fintype.card (G.neighborSet y) := Fintype.card_pos_iff.mpr ⟨e⟩
    have hc : Fintype.card (G.neighborSet y) = deg G y := by simp [deg,Set.ncard]
    calc
      _ = ∑ _v ∈ Finset.univ.erase e, km d z * down d z ^ (k+2) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hne : v.val ≠ a := fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        rw [pathKernel,forwardChild ht he ha hk (show G.Adj y v.val from v.property) hne]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem hm,Finset.card_univ,
          nsmul_eq_mul,Nat.cast_sub hdg,hc,Nat.cast_one]

theorem treeResidual (ht : G.IsTree) (hb : bounded G d) (hd : 3 ≤ d)
    {z : ℂ} (hz : 0 < z.im) (x y : V) :
    walkOp G d (pathKernel G d z x) y - z * pathKernel G d z x y =
      (if x = y then 1 else 0) +
      ((deg G y : ℂ)-d) * down d z / (scale d : ℂ) * pathKernel G d z x y := by
  have := (hb y).1.fintype
  have hs := (scaleComplex hd).1
  by_cases he : x = y
  · subst x
    have h : (∑' v : G.neighborSet y, pathKernel G d z y v.val) =
        (deg G y : ℂ) * (km d z * down d z) := by
      have heq : ∀ v : G.neighborSet y, pathKernel G d z y v.val = km d z * down d z := by
        intro v
        rw [pathKernel,SimpleGraph.dist_eq_one_iff_adj.mpr v.property,pow_one]
      simp only [heq,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp [deg,Set.ncard]
    rw [walkOp,h,pathKernel,SimpleGraph.dist_self,pow_zero,mul_one]
    simp only [ite_true]
    linear_combination diagonalEquation hd hz
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show G.dist x y ≠ 0 from fun h => he (ht.connected.dist_eq_zero_iff.mp h))
    rw [walkOp,sphereValues ht hb z hk,pathKernel,hk]
    simp only [he,ite_false,zero_add,Nat.succ_eq_add_one]
    field_simp
    linear_combination km d z * down d z ^ k * downEquation hd hz

theorem treeParity (ht : G.IsTree) (o x y : V) :
    (G.dist o x + G.dist o y) % 2 = G.dist x y % 2 := by
  obtain ⟨p,hp⟩ := ht.connected.exists_walk_length_eq_dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil => rw [Walk.length_nil]; omega
  | @cons a b c h p ih =>
    have hd := h.diff_dist_adj (u := o)
    have hne := ht.dist_ne_of_adj o h
    rw [Walk.length_cons]
    omega

theorem treeDepth (ht : G.IsTree) (o x y : V) :
    2 * ancestorDepth G o x y + G.dist x y = G.dist o x + G.dist o y := by
  have h := ht.connected.dist_triangle (u := x) (v := o) (w := y)
  rw [SimpleGraph.dist_comm (u := x) (v := o)] at h
  have hp := treeParity ht o x y
  rw [ancestorDepth]
  omega

theorem fullRow (ht : G.IsTree) (hb : bounded G d) (hd : 3 ≤ d)
    {z : ℂ} (hz : 0 < z.im) (h : ∀ x, deg G x = d) (x : V) :
    green G d z x = pathKernel G d z x := by
  apply rowUnique hb hz
  refine ⟨potentialSquare ht hb hd hz x,fun y => ?_⟩
  simpa only [h y,sub_self,zero_mul,zero_div,add_zero,walkOp] using treeResidual ht hb hd hz x y

theorem rootKesten (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    km d z * (1 - down d z ^ 2) = sc z := by
  have hs := (scaleComplex hd).2
  rw [down,div_pow,neg_sq,hs]
  exact kmSCmul hd hz

theorem rootCorrection (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    down d z / (scale d : ℂ) * km d z + down d z ^ 2 *
      (1 - down d z / (scale d : ℂ) * km d z) = 0 := by
  calc
    _ = down d z / (scale d : ℂ) * (km d z * (1-down d z^2)) + down d z^2 := by ring
    _ = 0 := by rw [rootKesten hd hz,down]; ring

theorem rootedRow (ht : G.IsTree) (hb : bounded G d) (hd : 3 ≤ d)
    {z : ℂ} (hz : 0 < z.im) (o : V) (ho : deg G o = d - 1)
    (h : ∀ y, y ≠ o → deg G y = d) (x : V) :
    green G d z x = fun y => pathKernel G d z x y -
      (down d z ^ (G.dist o x + 2)) * pathKernel G d z o y := by
  let f := pathKernel G d z x
  let g := pathKernel G d z o
  let a := down d z ^ (G.dist o x + 2)
  have hf := potentialSquare ht hb hd hz x
  have hg := potentialSquare ht hb hd hz o
  have hs : sqSum (fun y => f y - a*g y) :=
    (sq_iff _).mp (((sq_iff f).mpr hf).sub (((sq_iff g).mpr hg).const_smul a))
  apply rowUnique hb hz
  refine ⟨hs,fun y => ?_⟩
  change walkOp G d (fun v => f v - a * g v) y - z * (f y - a * g y) = _
  rw [walkLinear hb]
  have hlin : walkOp G d f y - a * walkOp G d g y - z * (f y - a * g y) =
      (walkOp G d f y - z*f y) - a * (walkOp G d g y - z*g y) := by ring
  rw [hlin]
  unfold f g
  rw [treeResidual ht hb hd hz,treeResidual ht hb hd hz]
  by_cases hy : y = o
  · subst y
    rw [ho,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,pathKernel,pathKernel,
      SimpleGraph.dist_self, SimpleGraph.dist_comm (u := x) (v := o)]
    simp only [ite_true,pow_zero,mul_one]
    unfold a
    linear_combination -(down d z ^ G.dist o x) * rootCorrection hd hz
  · simp [h y hy,Ne.symm hy]

theorem rootedFormula (ht : G.IsTree) (hb : bounded G d) (hd : 3 ≤ d)
    {z : ℂ} (hz : 0 < z.im) (o : V) (ho : deg G o = d - 1)
    (h : ∀ y, y ≠ o → deg G y = d) (x y : V) :
    green G d z x y = km d z * (1 - down d z ^ (2 * ancestorDepth G o x y + 2)) *
      down d z ^ G.dist x y := by
  rw [rootedRow ht hb hd hz o ho h]
  simp only [pathKernel]
  have hpow : down d z ^ (G.dist o x + 2) * down d z ^ G.dist o y =
      down d z ^ (2 * ancestorDepth G o x y + 2) * down d z ^ G.dist x y := by
    rw [← pow_add,← pow_add]
    congr 1
    have := treeDepth ht o x y
    omega
  linear_combination -km d z * hpow

theorem rootEntry (ht : G.IsTree) (hb : bounded G d) (hd : 3 ≤ d)
    {z : ℂ} (hz : 0 < z.im) (o : V) (ho : deg G o = d - 1)
    (h : ∀ y, y ≠ o → deg G y = d) : green G d z o o = sc z := by
  rw [rootedFormula ht hb hd hz o ho h]
  simpa [ancestorDepth] using rootKesten hd hz

/-- Proposition 5.1. The decaying root of the quadratic resolvent equation
    gives the regular-tree row. Correcting for the missing branch yields
    the second expression and the diagonal at the distinguished root. -/
-- [REPAIR] GENERALIZATION: The frozen statement proves the formulas for all d ≥ 3. This includes every d satisfying the larger degree bound in Section 3.1 (TeX lines 1355-1356). Neither formula changes.
theorem prove_claim_10 : Audit.A7271.claim_10 := by
  intro d hd V _ G ht hb z hz
  constructor
  · intro h x y
    exact congrFun (fullRow ht hb hd hz h x) y
  · intro o ho h
    exact ⟨rootedFormula ht hb hd hz o ho h,rootEntry ht hb hd hz o ho h⟩

end Sub.S10865
