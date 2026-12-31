import Mathlib
import Audit.A11319
import Audit.A11319s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11429

open scoped Classical
open Audit.A11319

def deficitOK {n : ℕ} (G : Net n) (d : ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ x, deg G x + g x ≤ d

noncomputable def normalized {n : ℕ} (G : Net n) (d : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if G.Adj i j then (scale d : ℂ)⁻¹ else 0

noncomputable def effective {n : ℕ} (G : Net n) (d : ℕ) (g : Fin n → ℕ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  normalized G d + Matrix.diagonal fun x =>
    (-sc z * ((d : ℂ) - g x - deg G x) / (scale d : ℂ)) / (scale d : ℂ)

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem keep_iff {T : Set V} {x y : V} :
    (keep G T).Adj x y ↔ x ∈ T ∧ y ∈ T ∧ G.Adj x y := by
  rw [keep, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id (fun e => ⟨e.2.1,e.1,e.2.2.symm⟩),
    fun h => ⟨h.2.2.ne, Or.inl h⟩⟩

theorem erase_iff {T : Set V} {x y : V} :
    (outside G T).Adj x y ↔ x ∉ T ∧ y ∉ T ∧ G.Adj x y := keep_iff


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

theorem summationDelta (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) (x : V)
    (f : V → ℂ) (hf : sqSum f) :
    (∑' y, f y * walkOp G d (green G d z x) y) =
      f x + z * ∑' y, f y * green G d z x y := by
  have hr := rowExists hg hz x
  have hs := productSq hf (show sqSum (green G d z x) from hr.1)
  have eq : ∀ y, f y * walkOp G d (green G d z x) y =
      (if y = x then f x else 0) + z * (f y * green G d z x y) := by
    intro y
    have hy := sub_eq_iff_eq_add.mp (hr.2 y)
    unfold walkOp
    rw [hy]
    by_cases hh : x = y
    · subst y; simp; ring
    · simp [hh,Ne.symm hh]; ring
  simp_rw [eq]
  have hδ : Summable (fun y => if y = x then f x else 0) :=
    summable_of_ne_finset_zero (s := {x}) (by intro y hy; simp at hy; simp [hy])
  rw [Summable.tsum_add hδ (hs.mul_left z),tsum_ite_eq,tsum_mul_left]

theorem greenSymm (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) (x y : V) :
    green G d z x y = green G d z y x := by
  have hx : sqSum (green G d z x) := (rowExists hg hz x).1
  have hy : sqSum (green G d z y) := (rowExists hg hz y).1
  have h := walkBilinear _ _ (edgeProduct hg hx hy) d
  rw [summationDelta hg hz y _ hx,summationDelta hg hz x _ hy] at h
  have eq : (∑' i, green G d z y i * green G d z x i) =
      ∑' i, green G d z x i * green G d z y i := tsum_congr fun _ => mul_comm _ _
  rw [eq] at h
  exact add_right_cancel h

theorem boundedSub {H : SimpleGraph V} (hg : bounded G d) (h : H ≤ G) : bounded H d := by
  intro x
  have hle : H.neighborSet x ⊆ G.neighborSet x := fun _ a => h a
  exact ⟨(hg x).1.subset hle,(Set.ncard_le_ncard hle (hg x).1).trans (hg x).2⟩

theorem resolveStep (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) (i y : V) :
    walkOp G d (green G d z i) y - z * green G d z i y = if i = y then 1 else 0 :=
  (rowExists hg hz i).2 y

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

theorem allWords {b : ℕ} {q : ℝ} (hq : 0 ≤ q) (hb : (b : ℝ)*q < 1) :
    Summable (fun s : List (Fin b) => q^s.length) := by
  let e : (Σ n, Fin n → Fin b) ≃ List (Fin b) :=
    (Equiv.sigmaCongrRight fun n => (Equiv.vectorEquivFin (Fin b) n).symm).trans
      (Equiv.sigmaFiberEquiv List.length)
  rw [← e.summable_iff]
  have he : ((fun s : List (Fin b) => q^s.length) ∘ e) =
      fun p : Σ n, Fin n → Fin b => q^p.1 := by
    funext p
    obtain ⟨n,f⟩ := p
    exact congrArg (q ^ ·) (((Equiv.vectorEquivFin (Fin b) n).symm f).property)
  rw [he,summable_sigma_of_nonneg (by intro; positivity)]
  refine ⟨fun n => (hasSum_fintype _).summable,?_⟩
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,← mul_pow]
  exact summable_geometric_of_lt_one (by positivity) hb

theorem optionSummable {A : Type} (f : Option A → ℝ)
    (h : Summable (fun a => f (some a))) : Summable f := by
  let g : Option A → ℝ := fun x => if x = none then f none else 0
  have hg : Summable g := by
    apply summable_of_ne_finset_zero (s := {none})
    intro a ha
    simp at ha
    simp [g,ha]
  have ht : Summable (f - g) := by
    apply (Function.Injective.summable_iff (g := @Option.some A) (by intro x y h; exact Option.some.inj h)
      (by rintro (_|x) h; · simp [g]
          exact (h ⟨x,rfl⟩).elim)).mp
    simpa [Function.comp_def,g] using h
  simpa using ht.add hg

variable {n d : ℕ} {G : Net n} {g : Fin n → ℕ}

noncomputable def propagate (G : Net n) (d : ℕ) (g : Fin n → ℕ) (z : ℂ) (f : Fin n → ℂ)
    (x : TreeVertex G d g) : ℂ :=
  match x.2 with
  | none => f x.1
  | some (_,s) => f x.1 * down d z ^ (s.length+1)

theorem radialSquare (G : Net n) (g : Fin n → ℕ) (hd : 3 ≤ d) {z : ℂ}
    (hz : 0 < z.im) (f : Fin n → ℂ) :
    Summable (fun x => ‖propagate G d g z f x‖^2) := by
  rw [summable_sigma_of_nonneg (by intro; positivity)]
  refine ⟨fun v => ?_,(hasSum_fintype _).summable⟩
  apply optionSummable
  rw [summable_prod_of_nonneg (by intro p; exact sq_nonneg _)]
  refine ⟨fun k => ?_,(hasSum_fintype _).summable⟩
  have h := allWords (sq_nonneg ‖down d z‖) (slimRatio hd hz)
  change Summable (fun s : List (Fin (d-1)) => ‖f v * down d z ^ (s.length+1)‖^2)
  apply (h.mul_left (‖f v‖^2 * ‖down d z‖^2)).congr
  intro s
  simp only [norm_mul,norm_pow,mul_pow,pow_succ,← pow_mul]
  ring

abbrev twig (G : Net n) (d : ℕ) (g : Fin n → ℕ) (v : Fin n) := Fin (d-g v-deg G v)
def rootV (G : Net n) (d : ℕ) (g : Fin n → ℕ) (v : Fin n) : TreeVertex G d g := ⟨v,none⟩
def shoot (G : Net n) (d : ℕ) (g : Fin n → ℕ) (v : Fin n)
    (k : twig G d g v) (s : List (Fin (d-1))) : TreeVertex G d g := ⟨v,some (k,s)⟩

def upOne (G : Net n) (d : ℕ) (g : Fin n → ℕ) (v : Fin n) (k : twig G d g v)
    (s : List (Fin (d-1))) : TreeVertex G d g :=
  match s with
  | [] => rootV G d g v
  | _ :: t => shoot G d g v k t

theorem rootNeighbours (v : Fin n) (x : TreeVertex G d g) :
    (extendTree G d g).Adj (rootV G d g v) x ↔
      (∃ y, G.Adj v y ∧ x = rootV G d g y) ∨ (∃ k, x = shoot G d g v k []) := by
  rw [extendTree,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,(⟨a,b,he,ha,hb⟩|⟨a,k,h⟩) | (⟨a,b,he,ha,hb⟩|⟨a,k,h⟩)⟩
    · have eq : v = a := congrArg Sigma.fst ha
      subst a; exact Or.inl ⟨b,he,hb⟩
    · rcases h with ⟨ha,hb⟩|⟨b,s,ha,_⟩
      · have eq : v = a := congrArg Sigma.fst ha
        subst a; exact Or.inr ⟨k,hb⟩
      · cases ha
    · have eq : v = b := congrArg Sigma.fst hb
      subst b; exact Or.inl ⟨a,he.symm,ha⟩
    · rcases h with ⟨_,ha⟩|⟨b,s,_,ha⟩ <;> cases ha
  · rintro (⟨y,h,rfl⟩|⟨k,rfl⟩)
    · exact ⟨fun e => h.ne (congrArg Sigma.fst e), Or.inl (.inl ⟨v,y,h,rfl,rfl⟩)⟩
    · exact ⟨by simp [rootV,shoot],Or.inl (.inr ⟨v,k,.inl ⟨rfl,rfl⟩⟩)⟩

theorem shootNeighbours (v : Fin n) (k : twig G d g v) (s : List (Fin (d-1))) (x : TreeVertex G d g) :
    (extendTree G d g).Adj (shoot G d g v k s) x ↔
      x = upOne G d g v k s ∨ ∃ b, x = shoot G d g v k (b :: s) := by
  rw [extendTree,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,(⟨a,b,_,ha,_⟩|⟨a,j,h⟩) | (⟨a,b,_,_,hb⟩|⟨a,j,h⟩)⟩
    · cases ha
    · rcases h with ⟨ha,_⟩|⟨b,t,ha,hb⟩
      · cases ha
      · cases ha
        exact .inr ⟨b,hb⟩
    · cases hb
    · rcases h with ⟨ha,hb⟩|⟨b,t,ha,hb⟩
      · cases hb
        exact .inl ha
      · cases hb
        exact .inl ha
  · rintro (rfl|⟨b,rfl⟩)
    · cases s with
      | nil => exact ⟨by simp [upOne,shoot,rootV],.inr (.inr ⟨v,k,.inl ⟨rfl,rfl⟩⟩)⟩
      | cons b s =>
        refine ⟨?_,.inr (.inr ⟨v,k,.inr ⟨b,s,rfl,rfl⟩⟩)⟩
        intro h
        simp [upOne,shoot] at h
    · refine ⟨?_,.inl (.inr ⟨v,k,.inr ⟨b,s,rfl,rfl⟩⟩)⟩
      intro h
      simp [shoot] at h

noncomputable def atRoot (G : Net n) (d : ℕ) (g : Fin n → ℕ) (v : Fin n) :
    (G.neighborSet v ⊕ twig G d g v) ≃ (extendTree G d g).neighborSet (rootV G d g v) :=
  Equiv.ofBijective
    (Sum.elim (fun y => ⟨rootV G d g y.val,(rootNeighbours _ _).mpr (.inl ⟨_,y.property,rfl⟩)⟩)
      (fun k => ⟨shoot G d g v k [],(rootNeighbours _ _).mpr (.inr ⟨k,rfl⟩)⟩)) (by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x => x.val.1) h))
      · have he : rootV G d g a.val = shoot G d g v b [] := congrArg Subtype.val h
        cases congrArg (fun p : TreeVertex G d g => p.2.isSome) he
      · have he : shoot G d g v a [] = rootV G d g b.val := congrArg Subtype.val h
        cases congrArg (fun p : TreeVertex G d g => p.2.isSome) he
      · have he : shoot G d g v a [] = shoot G d g v b [] := congrArg Subtype.val h
        cases he; rfl
    · rintro ⟨y,h⟩
      rcases (rootNeighbours _ _).mp h with ⟨a,ha,rfl⟩|⟨b,rfl⟩
      · exact ⟨Sum.inl ⟨a,ha⟩,rfl⟩
      · exact ⟨Sum.inr b,rfl⟩)

noncomputable def atShoot (G : Net n) (d : ℕ) (g : Fin n → ℕ) (v : Fin n)
    (k : twig G d g v) (s : List (Fin (d-1))) :
    (Unit ⊕ Fin (d-1)) ≃ (extendTree G d g).neighborSet (shoot G d g v k s) :=
  Equiv.ofBijective
    (Sum.elim (fun _ => ⟨upOne G d g v k s,(shootNeighbours _ _ _ _).mpr (.inl rfl)⟩)
      (fun b => ⟨shoot G d g v k (b::s),(shootNeighbours _ _ _ _).mpr (.inr ⟨b,rfl⟩)⟩)) (by
    have ho : ∀ b, upOne G d g v k s ≠ shoot G d g v k (b::s) := by
      intro b e
      cases s with
      | nil => cases e
      | cons c s =>
        have hh : s = b :: c :: s := by simpa [upOne,shoot] using e
        have ht := congrArg List.length hh
        simp at ht
        omega
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exact (ho b (congrArg Subtype.val h)).elim
      · exact (ho a (congrArg Subtype.val h.symm)).elim
      · have he : shoot G d g v k (a::s) = shoot G d g v k (b::s) := congrArg Subtype.val h
        cases he; rfl
    · rintro ⟨y,h⟩
      rcases (shootNeighbours _ _ _ _).mp h with rfl|⟨b,rfl⟩
      · exact ⟨Sum.inl (),rfl⟩
      · exact ⟨Sum.inr b,rfl⟩)

theorem extensionBound (hd : 3 ≤ d) (hg : deficitOK G d g) : bounded (extendTree G d g) d := by
  rintro ⟨v,(_|⟨k,s⟩)⟩
  · let e := atRoot G d g v
    have hh := Finite.of_equiv _ e
    refine ⟨Set.finite_coe_iff.mp hh,?_⟩
    change deg (extendTree G d g) (rootV G d g v) ≤ d
    rw [deg,← Nat.card_coe_set_eq,Nat.card_congr e.symm, Nat.card_sum,Nat.card_coe_set_eq,
      show Nat.card (twig G d g v) = d-g v-deg G v from Nat.card_fin _]
    have hc := hg v
    unfold deg at *
    omega
  · let e := atShoot G d g v k s
    have hh := Finite.of_equiv _ e
    refine ⟨Set.finite_coe_iff.mp hh,?_⟩
    change deg (extendTree G d g) (shoot G d g v k s) ≤ d
    rw [deg,← Nat.card_coe_set_eq,Nat.card_congr e.symm,Nat.card_sum,Nat.card_fin,show Nat.card Unit = 1 by simp]
    omega
open Matrix

noncomputable def shortMatrix (G : Net n) (d : ℕ) (g : Fin n → ℕ) (z : ℂ) :=
  effective G d g z - z • (1 : Matrix (Fin n) (Fin n) ℂ)

theorem walkAtRoot (hg : deficitOK G d g) (v : Fin n) (z : ℂ) (f : Fin n → ℂ) :
    walkOp (extendTree G d g) d (propagate G d g z f) (rootV G d g v) - z * f v =
    (shortMatrix G d g z *ᵥ f) v := by
  have h : (normalized G d *ᵥ f) v =
      (∑ y : G.neighborSet v, f y.val) / (scale d : ℂ) := by
    rw [Finset.sum_set_coe]
    have h' : (G.neighborSet v).toFinset = Finset.univ.filter (fun j => G.Adj v j) := by
      ext j
      simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [h',Finset.sum_filter,div_eq_inv_mul,Finset.mul_sum,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : G.Adj v y <;> simp [normalized,h]
  rw [walkOp,← (atRoot G d g v).tsum_eq,tsum_fintype,Fintype.sum_sum_type,
    shortMatrix,effective,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal,h]
  change ((∑ y : G.neighborSet v, f y.val) +
    (∑ _k : Fin (d-g v-deg G v), f v * down d z ^ (0+1))) / (scale d : ℂ) - z*f v = _
  have hdg := hg v
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub
    (by omega : deg G v ≤ d - g v),Nat.cast_sub (by omega : g v ≤ d),down]
  ring

theorem downEquation (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) :
    1 + ((d : ℂ)-1) * down d z ^ 2 = z * (scale d : ℂ) * down d z := by
  have hs : (scale d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_trans zero_lt_one (realScalarOut hd).1))
  have h2 : (scale d : ℂ) ^ 2 = (d : ℂ)-1 := by exact_mod_cast (realScalarOut hd).2.1
  rw [← h2,down,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hs),mul_assoc,mul_div_cancel₀ _ hs]
  linear_combination scQuadratic hz

theorem propagatedParent (v : Fin n) (k : twig G d g v) (s : List (Fin (d-1)))
    (z : ℂ) (f : Fin n → ℂ) :
    propagate G d g z f (upOne G d g v k s) = f v * down d z ^ s.length := by
  cases s <;> simp [upOne,propagate,rootV,shoot]

theorem walkAtShoot (v : Fin n) (k : twig G d g v) (s : List (Fin (d-1)))
    (hd : 3 ≤ d) {z : ℂ} (hz : 0 < z.im) (f : Fin n → ℂ) :
    walkOp (extendTree G d g) d (propagate G d g z f) (shoot G d g v k s) -
      z * propagate G d g z f (shoot G d g v k s) = 0 := by
  rw [walkOp, ← (atShoot G d g v k s).tsum_eq,tsum_fintype,Fintype.sum_sum_type,
    Fintype.sum_unique]
  change (propagate G d g z f (upOne G d g v k s) +
    (∑ _b : Fin (d-1), f v * down d z ^ (s.length+1+1))) / (scale d : ℂ) -
      z * (f v * down d z ^ (s.length+1)) = 0
  have hs : (scale d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_trans zero_lt_one (realScalarOut hd).1))
  rw [propagatedParent,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,sub_eq_zero,div_eq_iff hs,pow_succ,pow_succ]
  linear_combination f v * down d z ^ s.length * downEquation hd hz

theorem shortIsUnit (hd : 3 ≤ d) (hg : deficitOK G d g) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (shortMatrix G d g z) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro he
  obtain ⟨f,hf,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let u := waveOf (show sqSum (propagate G d g z f) from radialSquare G g hd hz f)
  have h := extensionBound hd hg
  have h0 : shiftOp h z u = 0 := by
    apply lp.ext
    funext x
    rw [pointwiseShift]
    rcases x with ⟨v,(_|⟨k,s⟩)⟩
    · exact (walkAtRoot hg v z f).trans (congrFun hk v)
    · exact walkAtShoot v k s hd hz f
  have hu : u = 0 := (shiftBijective h hz).injective (h0.trans (map_zero _).symm)
  apply hf
  funext v
  exact congrArg (fun t : Waves (TreeVertex G d g) => t (rootV G d g v)) hu

theorem reduceTree (hd : 3 ≤ d) (hg : deficitOK G d g) {z : ℂ} (hz : 0 < z.im)
    (i j : Fin n) : treeP G d g z i j = (shortMatrix G d g z)⁻¹ i j := by
  let A := shortMatrix G d g z
  let f := fun i => A⁻¹ i j
  have hu : IsUnit A := shortIsUnit hd hg hz
  have he : A *ᵥ f = (fun x => if j = x then 1 else 0) := by
    funext x
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M x j)
      (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hu))
    change (A * A⁻¹) x j = _
    rw [h,Matrix.one_apply]
    simp [eq_comm]
  have h := extensionBound hd hg
  have hr : resolventRow (extendTree G d g) d z (rootV G d g j) (propagate G d g z f) := by
    refine ⟨radialSquare G g hd hz f,?_⟩
    rintro ⟨v,(_|⟨k,s⟩)⟩
    · change walkOp (extendTree G d g) d (propagate G d g z f) (rootV G d g v) - z * f v = _
      rw [walkAtRoot hg]
      have hv := congrFun he v
      simp only [A] at hv
      rw [hv]
      by_cases hc : j = v
      · subst v; simp [rootV]
      · simp [rootV,hc]
    · have hn : rootV G d g j ≠ (⟨v,some (k,s)⟩ : TreeVertex G d g) := by
        intro h'
        cases congrArg (fun p : TreeVertex G d g => p.2.isSome) h'
      simp only [hn,ite_false]
      exact walkAtShoot v k s hd hz f
  change green (extendTree G d g) d z (rootV G d g i) (rootV G d g j) = f i
  rw [greenSymm h hz, rowUnique h hz hr]
  rfl

variable {V : Type} {G H : SimpleGraph V} {w : ℕ}

theorem sameConnected (le : H ≤ G)
    (sim : ∀ x y, G.Adj x y → H.Reachable x y) : H.Reachable = G.Reachable := by
  funext x y
  apply propext
  constructor
  · exact fun h => h.mono le
  · rintro ⟨p⟩
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (sim _ _ h).trans ih

/-- The loss in edge count at unchanged connectivity is bounded by the
    excess. Compare two spanning forests with the same partition. -/
theorem preservedLoss [Finite V] (hf : fewCycles G w) (le : H ≤ G)
    (he : H.Reachable = G.Reachable) : (G.edgeSet \ H.edgeSet).ncard ≤ w := by
  obtain ⟨F,hFG,hF,_,hc⟩ := hf
  obtain ⟨F',hFF,hFG',hF',hRG⟩ :=
    SimpleGraph.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hFG hF
  obtain ⟨T,hT,hA,hRT⟩ := H.exists_isAcyclic_reachable_eq_le
  have hsame : F'.ConnectedComponent = T.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent
    rw [hRG,hRT,he]
  have hf' := hF'.ncard_edgeSet_add_card_connectedComponent
  rw [hsame] at hf'
  have ht' := hA.ncard_edgeSet_add_card_connectedComponent
  have hcard : F.edgeSet.ncard ≤ F'.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFF)
  have hcard' : T.edgeSet.ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hT)
  rw [Set.ncard_sdiff (SimpleGraph.edgeSet_mono le)]
  rw [Set.ncard_sdiff (SimpleGraph.edgeSet_mono hFG)] at hc
  omega

variable {R k l : ℕ} {o x y : V}

theorem ballGrow (hx : x ∈ ballV G o k) (hxy : G.Adj x y) :
    y ∈ ballV G o (k+1) := by
  change G.edist o y ≤ ↑(k+1)
  calc
    _ ≤ G.edist o x + G.edist x y := SimpleGraph.edist_triangle
    _ ≤ _ := by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxy, Nat.cast_add, Nat.cast_one]
      exact add_le_add hx le_rfl

theorem smallBall (h : k ≤ R) (hx : x ∈ ballV G o k) :
    x ∈ ballV G o R :=
  le_trans (show G.edist o x ≤ k from hx) (by exact_mod_cast h)

theorem confinedWalk {D : SimpleGraph V} (p : H.Walk x y) (h : H ≤ G)
    (hx : x ∈ ballV G o k) (hlen : k+p.length ≤ R)
    (hm : ∀ a b, H.Adj a b → a ∈ ballV G o R → b ∈ ballV G o R → D.Adj a b) :
    D.Reachable x y := by
  induction p generalizing k with
  | nil => exact .rfl
  | cons e p ih =>
    rw [SimpleGraph.Walk.length_cons] at hlen
    have ht := ballGrow hx (h e)
    exact (hm _ _ e (smallBall (by omega) hx) (smallBall (by omega) ht)).reachable.trans
      (ih ht (by omega))

theorem confined {D : SimpleGraph V} (h : H ≤ G) (hx : x ∈ ballV G o k)
    (hl : H.edist x y ≤ l) (hle : k+l ≤ R)
    (hm : ∀ a b, H.Adj a b → a ∈ ballV G o R → b ∈ ballV G o R → D.Adj a b) :
    D.Reachable x y := by
  have ht : H.edist x y ≠ ⊤ := by
    intro he
    rw [he] at hl
    simp at hl
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top ht
  have hlen : p.length ≤ l := by exact_mod_cast (hp.trans_le hl)
  exact confinedWalk p h hx (by omega : k+p.length ≤ R) hm

theorem centreReach (hx : x ∈ ballV G o R) (hx' : x ∈ ballV G o l) :
    (keep (ballG G o R) (ballV G o l)).Reachable o x := by
  have hb : o ∈ ballV G o 0 := by simp [ballV]
  have hm : G.edist o x ≤ ↑(min R l) := by
    rcases le_total R l with h | h
    · rw [min_eq_left h]; exact hx
    · rw [min_eq_right h]; exact hx'
  apply confined le_rfl hb hm (by simp : 0 + min R l ≤ min R l)
  intro a b hab ha hb'
  exact keep_iff.mpr ⟨smallBall (min_le_right _ _) ha,smallBall (min_le_right _ _) hb',
    keep_iff.mpr ⟨smallBall (min_le_left _ _) ha,smallBall (min_le_left _ _) hb',hab⟩⟩

theorem atLeastThree {p : Params} (hp : p.ok) : 3 ≤ p.d := by
  have hw : (8 : ℝ) ≤ p.w := by exact_mod_cast hp.2.2.1
  have ht : (1 : ℝ) ≤ 2 ^ (2*p.w+45) := one_le_pow₀ (by norm_num)
  have h := hp.2.2.2
  by_contra! hsmall
  have hd : (p.d : ℝ) ≤ 2 := by exact_mod_cast (show p.d ≤ 2 by omega)
  have hscale : scale p.d ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  nlinarith

variable {n d l : ℕ} {G : Net n} {o : Fin n}

theorem unionBoundNat {A B : Type} [Finite A] [Finite B]
    (S : Set A) (f : A → Set B) (m : ℕ) (h : ∀ a ∈ S, (f a).ncard ≤ m) :
    (⋃ i ∈ S, f i).ncard ≤ S.ncard * m := by
  have hf := Set.toFinite S
  have hs := hf.ncard_biUnion_le f
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hs
  refine hs.trans ?_
  rw [Set.ncard_eq_toFinset_card _ hf, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun a ha => h a (hf.mem_toFinset.mp ha))

theorem smallZone (hG : regular G d) (v : Fin n) :
    (ballV G v 1).ncard ≤ d+1 := by
  have hs : ballV G v 1 ⊆ insert v (G.neighborSet v) := by
    intro x hx
    change G.edist v x ≤ (↑(1 : ℕ) : ℕ∞) at hx
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hx
    exact hx.elim (fun e => Or.inr e) (fun e => Or.inl e.symm)
  exact (Set.ncard_le_ncard hs).trans
    ((Set.ncard_insert_le _ _).trans_eq (congrArg (·+1) (hG v)))

def startsIn (G : Net n) (U : Set (Fin n)) := {e ∈ arcs G | e.1 ∈ U}

theorem startCount (hG : bounded G d) (U : Set (Fin n)) :
    (startsIn G U).ncard ≤ U.ncard * d := by
  let f := fun x : Fin n => (fun y => (x,y)) '' G.neighborSet x
  have hsub : startsIn G U ⊆ ⋃ x ∈ U, f x := by
    intro e he
    exact Set.mem_iUnion₂.mpr ⟨e.1,he.2,e.2,he.1,rfl⟩
  apply (Set.ncard_le_ncard hsub).trans
  exact unionBoundNat U f d (fun x _ => (Set.ncard_image_le (by toFinite_tac)).trans (hG x).2)

theorem regDeg (hG : regular G d) : bounded G d :=
  fun x => ⟨Set.toFinite _,(hG x).le⟩

theorem boundarySize (hG : regular G d) (T : Set (Fin n)) :
    (boundaryE G T).ncard ≤ T.ncard * d :=
  (Set.ncard_le_ncard (show boundaryE G T ⊆ startsIn G T from fun _ h => ⟨h.1,h.2.1⟩)).trans
    (startCount (regDeg hG) T)

theorem enlargeBall (G : Net n) (o : Fin n) (k : ℕ) :
    ballV G o (k+1) ⊆ ⋃ v ∈ ballV G o k, ballV G v 1 := by
  intro y h
  have h' : G.edist y o ≤ ↑(k+1) := by rw [SimpleGraph.edist_comm]; exact h
  obtain ⟨q,hq⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (show G.edist y o ≠ ⊤ by intro he; rw [he] at h'; simp at h')
  have hc : q.length ≤ k+1 := by exact_mod_cast hq.trans_le h'
  cases q with
  | nil => exact Set.mem_iUnion₂.mpr ⟨o,by simp [ballV],by simp [ballV]⟩
  | @cons _ v _ h p =>
    rw [SimpleGraph.Walk.length_cons] at hc
    refine Set.mem_iUnion₂.mpr ⟨v,?_,?_⟩
    · change G.edist o v ≤ ↑k
      rw [SimpleGraph.edist_comm]
      exact p.edist_le.trans (Nat.cast_le.mpr (by omega))
    · change G.edist v _ ≤ ↑(1 : ℕ)
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr h.symm,Nat.cast_one]

theorem ballUpper (hG : regular G d) (o : Fin n) (k : ℕ) :
    (ballV G o k).ncard ≤ (d+1)^k := by
  induction k with
  | zero =>
    have h0 : ballV G o 0 = {o} := by ext; simp [ballV]
    rw [h0,Set.ncard_singleton,pow_zero]
  | succ k ih =>
    rw [pow_succ]
    exact (Set.ncard_le_ncard (enlargeBall G o k)).trans
      ((unionBoundNat _ _ _ (fun i _ => smallZone hG i)).trans (Nat.mul_le_mul_right _ ih))

theorem fibreCard {A B : Type} [Fintype A] [Finite B] (s : Set A) (f : A → Set B)
    (disj : s.PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s.toFinset, (f i).ncard := by
  rw [(Set.toFinite s).ncard_biUnion (fun i _ => Set.toFinite (f i)) disj,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s)]
  congr 1
  ext i
  simp only [Set.mem_toFinset,Set.Finite.mem_toFinset]

theorem countColumns (E : Set (Edge n)) (U : Set (Fin n)) (h : ∀ e ∈ E, e.2 ∈ U) :
    E.ncard = ∑ i ∈ U.toFinset, ({x | (x,i) ∈ E} : Set (Fin n)).ncard := by
  let f := fun i => (fun x => (x,i)) '' {x : Fin n | (x,i) ∈ E}
  have he : E = ⋃ i ∈ U, f i := by
    ext e
    constructor
    · intro he
      exact Set.mem_iUnion₂.mpr ⟨e.2,h e he,e.1,he,rfl⟩
    · intro he
      obtain ⟨i,_,x,hx,rfl⟩ := Set.mem_iUnion₂.mp he
      exact hx
  have hd : U.PairwiseDisjoint f := by
    intro i _ j _ hn
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,ha⟩
    exact hn (Prod.mk.inj ha).2.symm
  calc
    _ = (⋃ i ∈ U, f i).ncard := congrArg Set.ncard he
    _ = _ := by
      rw [fibreCard U f hd]
      apply Finset.sum_congr rfl
      intro i _
      have hi : Function.Injective (fun x : Fin n => (x,i)) := fun _ _ h => (Prod.mk.inj h).1
      exact hi.injOn.ncard_image

theorem columnSum (U : Set (Fin n)) (d : ℕ) (f : Fin n → ℕ)
    (h : ∀ i ∈ U, f i = d) : (∑ i ∈ U.toFinset, f i) = U.ncard * d := by
  calc
    _ = ∑ _i ∈ U.toFinset, d :=
      Finset.sum_congr rfl (fun i hi => h i (Set.mem_toFinset.mp hi))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul, ← Set.ncard_eq_toFinset_card']

theorem divideArcs {d : ℕ} {G : Net n} (hG : regular G d) (T : Set (Fin n)) :
    (arcs (outside G T)).ncard + (boundaryE G T).ncard = Tᶜ.ncard * d := by
  rw [countColumns (arcs (outside G T)) Tᶜ (fun _ he => (erase_iff.mp he).2.1),
    countColumns (boundaryE G T) Tᶜ (fun _ he => he.2.2), ← Finset.sum_add_distrib]
  apply columnSum
  intro i hn
  change i ∉ T at hn
  have h1 : {x | (x,i) ∈ arcs (outside G T)} = G.neighborSet i \ T := by
    ext x
    simp only [arcs, Set.mem_ofPred_eq,erase_iff,Set.mem_sdiff,SimpleGraph.mem_neighborSet,
      SimpleGraph.adj_comm (u := x) (v := i)]
    tauto
  have h2 : {x | (x,i) ∈ boundaryE G T} = G.neighborSet i ∩ T := by
    ext x
    simp only [boundaryE,Set.mem_ofPred_eq,Set.mem_inter_iff,SimpleGraph.mem_neighborSet,
      SimpleGraph.adj_comm (u := x) (v := i)]
    tauto
  rw [h1,h2,add_comm,Set.ncard_inter_add_ncard_sdiff_eq_ncard]
  exact hG i


noncomputable def drawEquiv (G : Net n) (o : Fin n) (l : ℕ) :
    (samples G o l) ≃ ((boundaryE G (ballV G o l)) → arcs (outside G (ballV G o l))) where
  toFun s := fun i => ⟨s.val i.val,s.property.1 i.val i.property⟩
  invFun f := ⟨fun i => if h : i ∈ boundaryE G (ballV G o l) then (f ⟨i,h⟩).val else i,
    fun i hi => by simp only [hi,dite_true]; exact (f ⟨i,hi⟩).property,
    fun i hi => by simp only [hi,dite_false]⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ boundaryE G (ballV G o l)
    · simp only [h,dite_true]
    · simp only [h,dite_false]
      exact (s.property.2 i h).symm
  right_inv f := by
    funext i
    apply Subtype.ext
    simp only [i.property,dite_true]

theorem countDraws (G : Net n) (o : Fin n) (l : ℕ) :
    (samples G o l).ncard =
      (arcs (outside G (ballV G o l))).ncard ^ (boundaryE G (ballV G o l)).ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (drawEquiv G o l),Nat.card_fun,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq]

theorem halfArcs (hG : regular G d) (T : Set (Fin n)) (hT : 4*T.ncard ≤ n) :
    n*d ≤ 2 * (arcs (outside G T)).ncard := by
  have h := divideArcs hG T
  have hb := boundarySize hG T
  have ht := Set.ncard_add_ncard_compl T
  rw [Nat.card_fin] at ht
  have hn : 4*(T.ncard*d) ≤ n*d := by
    rw [←mul_assoc];exact Nat.mul_le_mul_right _ hT
  have he : T.ncard*d + Tᶜ.ncard*d = n*d := by rw [←add_mul, ht]
  omega

theorem sampleExists (hd : 0 < d) (hn : 0 < n)
    (ha : n*d ≤ 2 * (arcs (outside G (ballV G o l))).ncard) :
    (samples G o l).Nonempty := by
  apply (Set.ncard_pos (by toFinite_tac)).mp
  rw [countDraws]
  apply pow_pos
  have := Nat.mul_pos hn hd
  omega

open Filter Asymptotics

noncomputable def polyDeg (p : Params) : ℕ := 4 * (⌈p.a⌉₊+1)

theorem growthBall {p : Params} (hp : p.ok) (hl : p.admits n l)
    (hn : (p.d : ℝ)-1 ≤ logN n) :
    ((p.d : ℝ)+1)^l ≤ logN n ^ (polyDeg p) := by
  let b := (p.d : ℝ)-1
  have hd : (3 : ℝ) ≤ p.d := by exact_mod_cast atLeastThree hp
  have hb : 1 < b := by dsimp [b];linarith
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hn' : 0 < logN n := lt_of_lt_of_le hb0 hn
  have hself : Real.logb b b = 1 := by
    have h := Real.logb_rpow hb0 hb.ne' (x := (1 : ℝ))
    rwa [Real.rpow_one] at h
  have hy : 1 ≤ Real.logb b (logN n) := hself ▸
    ((Real.logb_le_logb hb hb0 hn').mpr hn)
  have h2 : Real.logb b (p.d+1 : ℝ) ≤ 2 := by
    have he : (p.d : ℝ)+1 ≤ b^2 := by dsimp [b];nlinarith
    have ht := (Real.logb_le_logb hb (by positivity) (by positivity)).mpr he
    rw [Real.logb_pow,hself,mul_one] at ht
    exact_mod_cast ht
  have ha : 0 ≤ p.a := le_trans (by norm_num : (0:ℝ) ≤ 4) hp.1.1.le
  have hstart : (p.start n : ℝ) ≤ (⌈p.a⌉₊+1 : ℝ) * Real.logb b (logN n) := by
    have hy0 : 0 ≤ Real.logb b (logN n) := le_trans zero_le_one hy
    refine le_trans (Nat.ceil_lt_add_one (mul_nonneg ha hy0)).le ?_
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.le_ceil p.a) hy0) hy
  have hl' : (l : ℝ) ≤ 2 * (p.start n : ℝ) := by exact_mod_cast hl.2
  apply (Real.logb_le_logb hb (by positivity) (by positivity)).mp
  rw [Real.logb_pow,Real.logb_pow]
  calc
    _ ≤ (l : ℝ) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (polyDeg p : ℝ) * Real.logb b (logN n) := by
      unfold polyDeg
      push_cast
      linarith

theorem logBound (m : ℕ) (C δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (logN n)^m ≤ ε * (n : ℝ)^δ := by
  have ho := ((isLittleO_log_rpow_rpow_atTop (m : ℝ) hd).const_mul_left C).bound he
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually ho] with n h
  simp only [Real.norm_eq_abs,Real.rpow_natCast] at h
  rw [abs_of_nonneg (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ n) δ)] at h
  exact le_trans (le_abs_self _) h


theorem eventualLog (d : ℕ) : ∀ᶠ n : ℕ in atTop, (d : ℝ)-1 ≤ logN n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop _)

theorem eventualArc {p : Params} (hp : p.ok) :
    ∀ᶠ n : ℕ in atTop, ∀ (o : Fin n) (l : ℕ), p.admits n l →
      ∀ G ∈ graphs n p.d, n*p.d ≤ 2 * (arcs (outside G (ballV G o l))).ncard := by
  filter_upwards [eventualLog p.d,logBound (polyDeg p) 4 1 1 zero_lt_one zero_lt_one] with n hn hm
  intro o l hl G hG
  apply halfArcs hG
  have hs : ((ballV G o l).ncard : ℝ) ≤ ((p.d : ℝ)+1)^l := by
    exact_mod_cast ballUpper (G := G) (d := p.d) hG o l
  have hu := hs.trans (growthBall hp hl hn)
  rw [Real.rpow_one,one_mul] at hm
  exact_mod_cast (show 4 * ((ballV G o l).ncard : ℝ) ≤ n by linarith)

variable {n w R d : ℕ} {G : Net n} {o x y : Fin n} {z : ℂ}
    {A : Fin n → Fin n → Prop} {σ : Equiv.Perm (Fin n)}

def Labelled (σ : Equiv.Perm (Fin n)) (G : Net n) (A : Fin n → Fin n → Prop) : Prop :=
  ∀ i j, A i j ↔ G.Adj (σ i) (σ j)

theorem labelChoice (h : Audit.A11319s24.regular A d) :
    ∃ G : Net n, Labelled (Equiv.refl _) G A := by
  refine ⟨SimpleGraph.fromRel A,fun i j => ?_⟩
  simp only [Equiv.refl_apply,SimpleGraph.fromRel_adj]
  exact ⟨fun ha => ⟨by rintro rfl;exact h.1 i ha,.inl ha⟩,
    fun ha => ha.2.elim id (h.2.1 j i).mp⟩

theorem cardTransport {α β : Type} [Finite α] [Finite β] (e : α ≃ β) (s : Finset α)
    (t : Set β) (h : ∀ i, i ∈ s ↔ e i ∈ t) : s.card = t.ncard := by
  rw [←Set.ncard_coe_finset]
  apply Set.ncard_congr (fun i _ => e i)
  · exact fun i hi => (h i).mp hi
  · exact fun _ _ _ _ he => e.injective he
  · intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i,(h i).mpr hj,rfl⟩

theorem degreeLabel (he : Labelled σ G A) (i : Fin n) :
    Audit.A11319s24.degree A i = deg G (σ i) := by
  unfold Audit.A11319s24.degree deg
  apply cardTransport σ
  intro j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborSet,he i j]

theorem regularLabel (he : Labelled σ G A) : Audit.A11319s24.regular A d ↔ regular G d := by
  constructor
  · intro h x
    obtain ⟨i,rfl⟩ := σ.surjective x
    exact (degreeLabel he i).symm.trans (h.2.2 i)
  · intro h
    exact ⟨fun u ha => ((he u u).mp ha).ne rfl,
      fun u v => (he u v).trans ((G.adj_comm _ _).trans (he v u).symm),
      fun i => (degreeLabel he i).trans (h _)⟩

theorem edistLabel (he : Labelled σ G A) (k : ℕ) (i j : Fin n) :
    Audit.A11319s24.within A k i j ↔ G.edist (σ i) (σ j) ≤ k := by
  constructor
  · rintro ⟨m,hm,p,hx,hy,hp⟩
    have hs : ∀ r ≤ m, G.edist (σ (p 0)) (σ (p r)) ≤ r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have ha := (he _ _).mp (hp r hr)
        apply SimpleGraph.edist_triangle (v:=σ (p r)) |>.trans
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha,Nat.cast_add,Nat.cast_one]
        exact add_le_add (ih (by omega)) le_rfl
    rw [←hx,←hy]
    exact (hs m le_rfl).trans (Nat.cast_le.mpr hm)
  · intro h
    obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (show G.edist (σ i) (σ j) ≠ ⊤ by intro hh;rw [hh] at h;simp at h)
    refine ⟨p.length,by exact_mod_cast hp.trans_le h,fun t => σ.symm (p.getVert t),
      by simp, by simp,?_⟩
    intro t ht
    apply (he _ _).mpr
    simpa only [Equiv.apply_symm_apply] using p.adj_getVert_succ ht

theorem memBallLabel (he : Labelled σ G A) (o i : Fin n) (R : ℕ) :
    i ∈ Audit.A11319s24.ball A R o ↔ σ i ∈ ballV G (σ o) R := by
  simp [Audit.A11319s24.ball,edistLabel he,ballV]

theorem labelOutside (he : Labelled σ G A) (o : Fin n) (l : ℕ) :
    Labelled σ (outside G (ballV G (σ o) l)) (Audit.A11319s24.removeVertices A (Audit.A11319s24.ball A l o)) := by
  intro i j
  simp only [Audit.A11319s24.removeVertices,memBallLabel he,he i j,erase_iff]

theorem pairsLabel (he : Labelled σ G A) (o : Fin n) (R : ℕ) :
    let B := Audit.A11319s24.ball A R o
    let E := Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ e.1 ∈ B ∧ e.2 ∈ B ∧ A e.1 e.2)
    E.card = (ballG G (σ o) R).edgeSet.ncard := by
  intro B E
  let H := ballG G (σ o) R
  have hm : ∀ u v, (u,v) ∈ E ↔ u < v ∧ H.Adj (σ u) (σ v) := by
    intro u v
    simp only [E,B,H,Finset.mem_filter,Finset.mem_univ,true_and,memBallLabel he,
      he u v,ballG,keep_iff]
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun e _ => s(σ e.1,σ e.2))
  · rintro ⟨u,v⟩ h
    exact ((hm u v).mp h).2
  · rintro ⟨u,v⟩ ⟨u',v'⟩ h h' hab
    have hlt := ((hm u v).mp h).1
    have hlt' := ((hm u' v').mp h').1
    rcases Sym2.eq_iff.mp hab with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact Prod.ext (σ.injective hx) (σ.injective hy)
    · have : u = v' := σ.injective hx
      have : v = u' := σ.injective hy
      omega
  · intro b
    induction b using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨i,rfl⟩ := σ.surjective u
      obtain ⟨j,rfl⟩ := σ.surjective v
      intro hb
      have ha : H.Adj (σ i) (σ j) := hb
      rcases lt_or_gt_of_ne (show i ≠ j from fun h => ha.ne (congrArg σ h)) with h|h
      · exact ⟨(i,j),(hm i j).mpr ⟨h,ha⟩,rfl⟩
      · exact ⟨(j,i),(hm j i).mpr ⟨h,ha.symm⟩,Sym2.eq_swap⟩

theorem compCount (G : Net n) (o : Fin n) (R : ℕ) :
    Nat.card (ballG G o R).ConnectedComponent + (ballV G o R).ncard = n+1 := by
  let B := ballV G o R
  let H := ballG G o R
  let f : Option (↥(Bᶜ : Set (Fin n))) → H.ConnectedComponent :=
    fun q => H.connectedComponentMk (Option.elim q o Subtype.val)
  have outsideEq (u v : Fin n) (hu : u ∉ B) (hr : H.Reachable u v) : u = v := by
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons h _ => exact (hu (keep_iff.mp h).1).elim
  have ho : o ∈ B := by simp [B,ballV]
  have hi : Function.Injective f := by
    rintro (_|a) (_|b) h
    · rfl
    · have hb := outsideEq b.val o b.property (SimpleGraph.ConnectedComponent.exact h.symm)
      exact (b.property (hb.symm ▸ ho)).elim
    · have ha := outsideEq a.val o a.property (SimpleGraph.ConnectedComponent.exact h)
      exact (a.property (ha.symm ▸ ho)).elim
    · exact congrArg some (Subtype.ext (outsideEq a.val b.val a.property
        (SimpleGraph.ConnectedComponent.exact h)))
  have sur : Function.Surjective f := by
    intro q
    induction q using SimpleGraph.ConnectedComponent.ind with
    | _ i =>
      by_cases h : i ∈ B
      · refine ⟨none,SimpleGraph.ConnectedComponent.sound ?_⟩
        have ht : keep H B ≤ H := fun _ _ e => (keep_iff.mp e).2.2
        exact (centreReach (G:=G) (o:=o) (R:=R) (l:=R) h h).mono ht
      · exact ⟨some ⟨i,h⟩,rfl⟩
  have hsum := Set.ncard_compl_add_ncard B
  rw [Nat.card_fin] at hsum
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨hi,sur⟩),
    Nat.card_eq_fintype_card,Fintype.card_option,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  change Bᶜ.ncard + 1 + B.ncard = n + 1
  omega

theorem excessEq (he : Labelled σ G A) (o : Fin n) (R : ℕ) :
    Audit.A11319s24.ballExcess A R o =
      (ballG G (σ o) R).edgeSet.ncard + 1 - (ballV G (σ o) R).ncard := by
  have hcard := pairsLabel he o R
  have hball := cardTransport σ (Audit.A11319s24.ball A R o) (ballV G (σ o) R) (fun i => memBallLabel he o i R)
  dsimp only [Audit.A11319s24.ballExcess] at hcard ⊢
  rw [hball,hcard]

theorem excessLabel (he : Labelled σ G A) (o : Fin n) (R w : ℕ) :
    Audit.A11319s24.ballExcess A R o ≤ w ↔ fewCycles (ballG G (σ o) R) w := by
  let H := ballG G (σ o) R
  obtain ⟨T,ht,ha,hc⟩ := H.exists_isAcyclic_reachable_eq_le
  have ht' : T.ConnectedComponent = H.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent;rw [hc]
  have heq := ha.ncard_edgeSet_add_card_connectedComponent
  rw [ht',Nat.card_fin] at heq
  have hcc := compCount G (σ o) R
  have hh : Audit.A11319s24.ballExcess A R o = (H.edgeSet \ T.edgeSet).ncard := by
    rw [excessEq he,Set.ncard_sdiff (SimpleGraph.edgeSet_mono ht)]
    unfold H at *
    omega
  rw [hh]
  exact ⟨fun h => ⟨T,ht,ha,Set.toFinite _,h⟩, fun h => preservedLoss h ht hc⟩

theorem noExcessLabel (he : Labelled σ G A) (o : Fin n) (R : ℕ) :
    0 < Audit.A11319s24.ballExcess A R o ↔ ¬(ballG G (σ o) R).IsAcyclic := by
  rw [← not_le,excessLabel he]
  apply not_congr
  constructor
  · rintro ⟨F,hF,hA,_,hc⟩
    have heq : ballG G (σ o) R ≤ F := by
      intro i j hij
      by_contra hn
      have hmem : s(i,j) ∈ (ballG G (σ o) R).edgeSet \ F.edgeSet := ⟨hij,hn⟩
      exact (Nat.not_lt_of_ge hc) ((Set.ncard_pos (by toFinite_tac)).mpr ⟨_,hmem⟩)
    exact le_antisymm hF heq ▸ hA
  · intro h
    exact ⟨_,le_rfl,h,Set.toFinite _,by simp⟩

theorem baseLabel (he : Labelled σ G A) (p : Params) :
    Audit.A11319s24.barOmega A p.d p.w (p.R n) p.δ ↔ p.bar G := by
  have hcount := cardTransport σ
    (Finset.univ.filter (fun x => 0 < Audit.A11319s24.ballExcess A (p.R n) x))
    {x | ¬ (ballG G x (p.R n)).IsAcyclic} (fun i => by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq,noExcessLabel he])
  simp only [Audit.A11319s24.barOmega,Params.bar,shortStructure,regularLabel he,excessLabel he,hcount]
  exact and_congr_right (fun _ => and_congr_left
    (fun _ => ⟨fun h i => by obtain ⟨j,rfl⟩ := σ.surjective i; exact h j,
      fun h j => h (σ j)⟩))

theorem finiteResolvent (hg : bounded G d) (hz : 0 < z.im) :
    (normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = Matrix.of (green G d z) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  ext i j
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.mul_apply,smul_eq_mul]
  have hw : (∑ k, Matrix.of (green G d z) i k * normalized G d k j) =
      walkOp G d (green G d z i) j := by
    rw [walkOp,tsum_fintype,Finset.sum_set_coe]
    have hset : (G.neighborSet j).toFinset = Finset.univ.filter (fun k => G.Adj j k) := by
      ext k; simp
    rw [hset,Finset.sum_filter,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    by_cases ha : G.Adj j k
    · simp [ha,normalized,ha.symm,div_eq_mul_inv]
    · have hb : ¬G.Adj k j := fun h => ha h.symm
      simp [ha,hb,normalized]
  rw [hw]
  by_cases h : i = j <;> simpa only [Matrix.of_apply,h,ite_true,ite_false] using resolveStep hg hz i j

theorem matrixLabel (he : Labelled σ G A) (s : Fin n → ℂ) (d : ℕ) (z : ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ i j, M (σ i) (σ j) = normalized G d (σ i) (σ j) -
      (if i = j then z + s i else 0)) (i j : Fin n) :
    Audit.A11319s24.shiftedInverse A d z s i j = M⁻¹ (σ i) (σ j) := by
  have hA : Matrix.of (fun u v : Fin n =>
      (if A u v then (Real.sqrt ((d : ℝ)-1) : ℂ)⁻¹ else 0) -
      (if u = v then z + s u else 0)) = M.submatrix σ σ := by
    ext u v
    simp only [Matrix.of_apply,Matrix.submatrix_apply,hm,normalized,scale,he u v]
  unfold Audit.A11319s24.shiftedInverse
  rw [hA,Matrix.inv_submatrix_equiv]
  rfl

theorem greenLabel (he : Labelled σ G A) (hg : bounded G d) (hz : 0 < z.im)
    (i j : Fin n) : Audit.A11319s24.green A d z i j = green G d z (σ i) (σ j) := by
  change _ = (Matrix.of (green G d z)) (σ i) (σ j)
  rw [←finiteResolvent hg hz]
  apply matrixLabel he (fun _ => 0)
  intro u v
  by_cases hh : u = v <;> simp [hh,Equiv.injective σ |>.eq_iff]

theorem shortLabel (he : Labelled σ G A) (r : ℕ) (i j : Fin n) :
    Labelled σ (localEdges G (σ i) (σ j) r) (Audit.A11319s24.shortEdges A r i j) := by
  have part : ∀ u v, G.edist (σ i) (σ u) + 1 + G.edist (σ v) (σ j) ≤ r ↔
      ∃ a b : ℕ, a+1+b ≤ r ∧ Audit.A11319s24.within A a i u ∧ Audit.A11319s24.within A b v j := by
    intro u v
    constructor
    · intro h
      have h₁ : G.edist (σ i) (σ u) ≠ ⊤ := by intro e;rw [e] at h;simp at h
      have h₂ : G.edist (σ v) (σ j) ≠ ⊤ := by intro e;rw [e] at h;simp at h
      obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp h₁
      obtain ⟨b,hb⟩ := ENat.ne_top_iff_exists.mp h₂
      rw [←ha,←hb] at h
      exact ⟨a,b,by exact_mod_cast h,(edistLabel he _ _ _).mpr ha.ge,(edistLabel he _ _ _).mpr hb.ge⟩
    · rintro ⟨a,b,hc,ha,hb⟩
      have h₁ := (edistLabel he _ _ _).mp ha
      have h₂ := (edistLabel he _ _ _).mp hb
      exact le_trans (add_le_add (add_le_add h₁ le_rfl) h₂) (by exact_mod_cast hc)
  intro u v
  rw [Audit.A11319s24.shortEdges,he,localEdges,SimpleGraph.fromRel_adj,part,part]
  constructor
  · rintro ⟨huv,a,b,hc,h|h⟩
    · exact ⟨huv.ne,.inl ⟨huv,a,b,hc,h⟩⟩
    · exact ⟨huv.ne,.inr ⟨huv.symm,a,b,hc,h⟩⟩
  · rintro ⟨_,⟨huv,a,b,hc,h⟩|⟨huv,a,b,hc,h⟩⟩
    · exact ⟨huv,a,b,hc,.inl h⟩
    · exact ⟨huv.symm,a,b,hc,.inr h⟩

theorem localSub (G : Net n) (x y : Fin n) (r : ℕ) :
    localEdges G x y r ≤ G := by
  intro u v h
  rw [localEdges,SimpleGraph.fromRel_adj] at h
  exact h.2.elim (fun e => e.1) (fun e => e.1.symm)

theorem localLabel (he : Labelled σ G A) (hg : bounded G d) (hd : 3 ≤ d) (hz : 0 < z.im)
    (r : ℕ) (i j : Fin n) :
    Audit.A11319s24.localized A d z (sc z) r i j = localP G d r z (σ i) (σ j) := by
  let H := localEdges G (σ i) (σ j) r
  let g := fun v => d-deg G v
  have hsub : H ≤ G := localSub G _ _ _
  have hdeg : ∀ v, deg H v ≤ deg G v := fun v =>
    Set.ncard_le_ncard (show H.neighborSet v ⊆ G.neighborSet v from fun _ h => hsub h)
  have hg' : deficitOK H d g := by
    intro v
    have := hdeg v
    have hd' := (hg v).2
    unfold g;omega
  change _ = treeP H d g z (σ i) (σ j)
  rw [reduceTree hd hg' hz]
  unfold Audit.A11319s24.localized
  apply matrixLabel (shortLabel he r i j)
  intro u v
  have h₁ := degreeLabel he u
  have h₂ : Audit.A11319s24.degree (Audit.A11319s24.shortEdges A r i j) u = deg H (σ u) :=
    degreeLabel (shortLabel he r i j) u
  have hs : (scale d : ℂ)^2 = (d : ℂ)-1 := by
    exact_mod_cast (realScalarOut hd).2.1
  by_cases huv : u = v
  · subst v
    simp only [shortMatrix,effective,Matrix.sub_apply,Matrix.add_apply,
      Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one,ite_true,h₁,h₂,g]
    rw [Nat.cast_sub (hg _).2,Nat.cast_sub (hdeg _),div_div,
      ←pow_two,hs]
    ring
  · have hne : σ u ≠ σ v := σ.injective.ne huv
    simp [shortMatrix,effective,huv,hne,H]

theorem paramsLabel (p : Params) :
    Audit.A11319s24.parameters p.a p.w p.d p.δ p.κ ↔ p.ok := by
  unfold Audit.A11319s24.parameters Params.ok Params.rangeOK hypotheses scale
  tauto

theorem scLabel (z m : ℂ) : Audit.A11319s24.semicircle z m ↔ 0 < z.im ∧ m = sc z := by
  constructor
  · rintro ⟨hz,hm,he⟩
    have hh := (pointDisk z hz).1.1
    have hs : m + sc z + z ≠ 0 := by
      intro h
      have h₁ := congrArg Complex.im h
      simp only [Complex.add_im,Complex.zero_im] at h₁
      linarith
    have hprod : (m - sc z) * (m + sc z + z) = 0 := by
      linear_combination he - scQuadratic hz
    exact ⟨hz,sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hs)⟩
  · rintro ⟨hz,rfl⟩
    exact ⟨hz,(pointDisk z hz).1.1,by linear_combination scQuadratic hz⟩

theorem outsideBounds {d : ℕ} (hg : regular G d) (T : Set (Fin n)) :
    bounded (outside G T) d := by
  apply boundedSub (G:=G) (fun x => ⟨Set.toFinite _,(hg x).le⟩)
  exact fun _ _ e => (erase_iff.mp e).2.2

theorem plusLabel (p : Params) (hp : p.ok) (he : Labelled σ G A) (hz : 0 < z.im)
    (o : Fin n) (l : ℕ) :
    Audit.A11319s24.omegaPlus A o p.d p.w l (p.R n) p.δ z (sc z) ↔
      plusAt p G (σ o) l z := by
  unfold Audit.A11319s24.omegaPlus plusAt
  dsimp only
  rw [baseLabel he p]
  apply and_congr_right
  intro hb
  have hg := outsideBounds hb.1 (ballV G (σ o) l)
  have hed := labelOutside he o l
  have hd := atLeastThree hp
  constructor
  · intro h i hi j hj
    obtain ⟨u,rfl⟩ := σ.surjective i
    obtain ⟨v,rfl⟩ := σ.surjective j
    have h' := h u v (fun hh => hi ((memBallLabel he _ _ _).mp hh))
      (fun hh => hj ((memBallLabel he _ _ _).mp hh))
    rw [greenLabel hed hg hz,localLabel hed hg hd hz] at h'
    exact h'
  · intro h i j hi hj
    rw [greenLabel hed hg hz,localLabel hed hg hd hz]
    exact h (σ i) (fun h => hi ((memBallLabel he _ _ _).mpr h))
      (σ j) (fun h => hj ((memBallLabel he _ _ _).mpr h))

theorem linkLabel (p : Params) (he : Labelled σ G A) (hz : 0 < z.im) {l : ℕ}
    (hg : regular G p.d) (o x y : Fin n) (s : Draw n)
    (hx : σ x ∉ ballV G (σ o) l) (hy : σ y ∉ ballV G (σ o) l) :
    Audit.A11319s24.linked (Audit.A11319s24.removeVertices A (Audit.A11319s24.ball A l o)) p.d z
      (p.M n l) (2*l+1) x y ↔ (Swap.mk G (σ o) l s).similar p z (σ x) (σ y) := by
  have hed := labelOutside he o l
  have hb := outsideBounds hg (ballV G (σ o) l)
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    rw [greenLabel hed hb hz] at h
    exact ⟨hx,hy,σ u,σ v,(edistLabel hed _ _ _).mp hu,(edistLabel hed _ _ _).mp hv,h⟩
  · rintro ⟨_,_,u,v,hu,hv,h⟩
    obtain ⟨i,rfl⟩ := σ.surjective u
    obtain ⟨j,rfl⟩ := σ.surjective v
    refine ⟨i,j,(edistLabel hed _ _ _).mpr hu,(edistLabel hed _ _ _).mpr hv,?_⟩
    rw [greenLabel hed hb hz]
    exact h

theorem changeCentre (o : Fin n) :
    ∃ (σ : Equiv.Perm (Fin n)) (i : Fin n), i.val = 0 ∧ σ i = o := by
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt o.isLt⟩
  exact ⟨Equiv.swap i o,i,rfl,Equiv.swap_apply_left ..⟩

variable {μ : ℕ} {l : ℕ}

theorem labelBoundary (he : Labelled σ G A) (o : Fin n) (l : ℕ) :
    (Audit.A11319s24.boundary A (Audit.A11319s24.ball A l o)).card =
    (boundaryE G (ballV G (σ o) l)).ncard := by
  apply cardTransport (Equiv.prodCongr σ σ)
  rintro ⟨i,j⟩
  simp only [Audit.A11319s24.boundary,Finset.mem_filter,Finset.mem_univ,true_and,memBallLabel he,
    he i j,boundaryE,Set.mem_ofPred_eq,Equiv.prodCongr_apply,Prod.map_apply]
  tauto

theorem matchingCard {U V : Type} [Finite U] [Finite V] (s : Set U) (t : Set V)
    (f : U → V) (hf : Set.BijOn f s t) (P : U → Prop) (Q : V → Prop)
    (h : ∀ a ∈ s, P a ↔ Q (f a)) :
    {u ∈ s | P u}.ncard = {v ∈ t | Q v}.ncard := by
  apply Set.ncard_congr (fun i _ => f i)
  · exact fun i hi => ⟨hf.mapsTo hi.1,(h _ hi.1).mp hi.2⟩
  · exact fun _ _ hi hj => hf.injOn hi.1 hj.1
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := hf.surjOn hj.1
    exact ⟨i,⟨hi,(h i hi).mpr hj.2⟩,rfl⟩

theorem probTransport {U V : Type} [Finite U] [Finite V] (s : Set U) (t : Finset V)
    (f : U → V) (hf : Set.BijOn f s (t : Set V)) (P : U → Prop) (Q : V → Prop)
    [DecidablePred Q] (h : ∀ a ∈ s, P a ↔ Q (f a)) :
    chance s P = ((t.filter Q).card : ℝ) / t.card := by
  have ht : {v ∈ (t : Set V) | Q v} = ↑(t.filter Q) := by ext; simp
  unfold chance
  rw [matchingCard s t f hf P Q h,ht,Set.ncard_coe_finset,
    hf.ncard_eq,Set.ncard_coe_finset]

def sampleMap (σ : Equiv.Perm (Fin n)) (b : Fin μ → Edge n) (s : Draw n)
    (i : Fin μ) : Edge n := (σ.symm (s (b i)).1,σ.symm (s (b i)).2)

theorem drawMapBij (he : Labelled σ G A)
    (b : Fin μ ≃ ↥(boundaryE G (ballV G (σ o) l))) :
    Set.BijOn (sampleMap σ (fun i => (b i).val)) (samples G (σ o) l)
      (↑(Audit.A11319s24.draws (Audit.A11319s24.removeVertices A (Audit.A11319s24.ball A l o)) μ) : Set (Fin μ → Edge n)) := by
  let D := Audit.A11319s24.removeVertices A (Audit.A11319s24.ball A l o)
  have hd := labelOutside he o l
  have mem : ∀ t : Fin μ → Edge n,
      t ∈ (↑(Audit.A11319s24.draws D μ) : Set (Fin μ → Edge n)) ↔ ∀ i, D (t i).1 (t i).2 := by
    intro t; simp [Audit.A11319s24.draws]
  constructor
  · intro s hs
    apply (mem _).mpr
    intro i
    apply (hd _ _).mpr
    simp only [sampleMap,Equiv.apply_symm_apply]
    exact hs.1 _ (b i).property
  constructor
  · intro s hs t ht heq
    funext a
    by_cases ha : a ∈ boundaryE G (ballV G (σ o) l)
    · obtain ⟨i,hi⟩ := b.surjective ⟨a,ha⟩
      have h := congrFun heq i
      simp only [sampleMap,hi,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
      exact Prod.ext h.1 h.2
    · exact (hs.2 _ ha).trans (ht.2 _ ha).symm
  · intro t ht
    have h := (mem t).mp ht
    let g : ↥(boundaryE G (ballV G (σ o) l)) → arcs (outside G (ballV G (σ o) l)) :=
      fun j => ⟨(σ (t (b.symm j)).1,σ (t (b.symm j)).2),(hd _ _).mp (h _)⟩
    let s := (drawEquiv G (σ o) l).symm g
    refine ⟨s.val,s.property,?_⟩
    funext i
    have hs : s.val (b i).val = (g (b i)).val :=
      congrArg Subtype.val (congrFun ((drawEquiv G (σ o) l).apply_symm_apply g) (b i))
    simp only [sampleMap,hs,g,Equiv.symm_apply_apply,Prod.mk.eta]

theorem probabilityLabel (p : Params) (he : Labelled σ G A) (hz : 0 < z.im)
    (hg : regular G p.d) (o x : Fin n) (l : ℕ)
    (hx : σ x ∉ ballV G (σ o) l)
    (b : Fin μ ≃ ↥(boundaryE G (ballV G (σ o) l))) (i : Fin μ) :
    chance (samples G (σ o) l) (fun s =>
      (Swap.mk G (σ o) l s).similar p z (s (b i).val).1 (σ x)) =
    Audit.A11319s24.linkProbability (Audit.A11319s24.removeVertices A (Audit.A11319s24.ball A l o))
      p.d z (p.M n l) (2*l+1) μ i x := by
  let D := Audit.A11319s24.removeVertices A (Audit.A11319s24.ball A l o)
  let Q := fun t : Fin μ → Edge n => Audit.A11319s24.linked D p.d z (p.M n l) (2*l+1) (t i).1 x
  apply probTransport _ (Audit.A11319s24.draws D μ) _ (drawMapBij he b) _ Q
  intro s hs
  let y := σ.symm (s (b i).val).1
  have hy : σ y ∉ ballV G (σ o) l := by
    dsimp only [y];rw [Equiv.apply_symm_apply]
    exact (erase_iff.mp (hs.1 _ (b i).property)).1
  have h := linkLabel p he hz hg o y x s hy hx
  unfold y at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

noncomputable def boundaryIso (he : Labelled σ G A) (o : Fin n) (l : ℕ) :
    Fin (Audit.A11319s24.boundary A (Audit.A11319s24.ball A l o)).card ≃ ↥(boundaryE G (ballV G (σ o) l)) :=
  (Fintype.equivFinOfCardEq (by
    rw [labelBoundary he o l,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card])).symm

/-- Lemma 9.4. Renumbering the entire sample space preserves the single-coordinate event. -/
-- [REPAIR] The first version also asserts nonempty sample fibres. For fixed degree and the specified radii we prove this on the full eventual tail using a lower bound on the number of surviving edges.
theorem solution : Audit.A11319.claim_24 ↔ Audit.A11319s24.claim_1 := by
  constructor
  · intro h α w d δ κ hp
    let p : Params := ⟨α,w,d,δ,κ⟩
    have ok : p.ok := (paramsLabel p).mp hp
    obtain ⟨n₀,h₀⟩ := h p ok
    refine ⟨max n₀ (d+2),by omega,?_⟩
    intro n hn he l hl hu z m hm A o _ hG T D r M μ x hx i
    obtain ⟨hz,rfl⟩ := (scLabel z m).mp hm
    obtain ⟨G,ha⟩ := labelChoice hG.1.1
    have hplus : plusAt p G o l z := (plusLabel p ok ha hz o l).mp hG
    have hx' : x ∉ ballV G o l := fun ht => hx ((memBallLabel ha o x l).mpr ht)
    let b := boundaryIso ha o l
    have hdn : p.d < n := by change d < n;omega
    have h' := (h₀ n (by omega) (by omega) hdn he G o l z ⟨hl,hu⟩ hz hplus x hx'
      (b i).val (b i).property).2
    exact (probabilityLabel p ha hz hplus.1.1 o x l hx' b i).symm.trans_le h'
  · intro h p hp
    obtain ⟨n₀,_,h₀⟩ := h p.a p.w p.d p.δ p.κ ((paramsLabel p).mpr hp)
    obtain ⟨n₁,h₁⟩ := eventually_atTop.mp (eventualArc hp)
    refine ⟨max n₀ n₁,?_⟩
    intro n hn hn2 _ he G r l z hl hz hplus x hx i hi
    have hd : 0 < p.d := lt_of_lt_of_le (by decide : 0 < 3) (atLeastThree hp)
    refine ⟨sampleExists hd (by omega) (h₁ n (by omega) r l hl G hplus.1.1),?_⟩
    obtain ⟨σ,o,ho,hor⟩ := changeCentre r
    subst r
    let A := fun i j => G.Adj (σ i) (σ j)
    have ha : Labelled σ G A := fun _ _ => Iff.rfl
    have hm := (scLabel z (sc z)).mpr ⟨hz,rfl⟩
    have hg := (plusLabel p hp ha hz o l).mpr hplus
    obtain ⟨y,rfl⟩ := σ.surjective x
    let b := boundaryIso ha o l
    obtain ⟨j,hj⟩ := b.surjective ⟨i,hi⟩
    have hb := h₀ n (by omega) he l hl.1 hl.2 z (sc z) hm A o ho hg y
      (fun h => hx ((memBallLabel ha o y l).mp h)) j
    have h₃ := (probabilityLabel p ha hz hplus.1.1 o y l hx b j).trans_le hb
    rw [hj] at h₃
    exact h₃

end Sub.S11429
