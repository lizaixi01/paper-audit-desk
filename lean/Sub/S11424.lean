import Mathlib
import Audit.A11319
import Audit.A11319s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11424

open scoped Classical
open Audit.A11319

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

theorem wardEnergy (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) (x : V) :
    ∑' y, ‖green G d z x y‖^2 = (green G d z x x).im / z.im := by
  have he := rowExists hg hz x
  let u := waveOf (show sqSum (green G d z x) from he.1)
  have eu := (unitRow hg x u (z := z)).mpr he
  change hilbOp hg u - (algebraMap ℂ (Waves V →L[ℂ] Waves V) z) u = _ at eu
  rw [ContinuousLinearMap.algebraMap_apply] at eu
  have eq := congrArg (fun v : Waves V => inner ℂ u v) eu
  simp only [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    lp.inner_single_right,RCLike.inner_apply,one_mul] at eq
  have him := congrArg Complex.im eq
  have hsa : (inner ℂ u (hilbOp hg u)).im = 0 := (normalSymm hg).im_inner_self_apply u
  simp only [Complex.sub_im,Complex.mul_im,Complex.conj_im,hsa,
    RCLike.ofReal_eq_complex_ofReal] at him
  have hs : ‖u‖^2 = ∑' y, ‖green G d z x y‖^2 := by
    change ‖u‖^2 = ∑' y, ‖u y‖^2
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u
  rw [← hs,eq_div_iff hz.ne']
  change _ = (u x).im
  norm_num [pow_two] at him ⊢
  linarith

theorem greenDiagNZ (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) (x : V) :
    green G d z x x ≠ 0 := by
  intro he
  have hr := rowExists hg hz x
  have hw := wardEnergy hg hz x
  rw [he,Complex.zero_im,zero_div] at hw
  have hzero : ∀ y, green G d z x y = 0 := by
    intro y
    have hh := hr.1.le_tsum y (fun i _ => sq_nonneg _)
    rw [hw] at hh
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (green G d z x y)])
  have heq := hr.2 x
  simp [hzero] at heq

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

theorem zeroRemoved (d : ℕ) (f : V → ℂ) (j y : V) (h : f j = 0) :
    walkOp (outside G {j}) d f y = if j = y then 0 else walkOp G d f y := by
  unfold walkOp
  rw [tsum_subtype,tsum_subtype]
  split
  · rename_i hh
    subst y
    have he : (outside G {j}).neighborSet j = ∅ := by
      ext x
      simp [erase_iff]
    simp [he]
  · rename_i hh
    congr 1
    apply tsum_congr
    intro k
    by_cases he : k = j
    · subst k
      simp [Set.indicator,h]
    · simp [Set.indicator,erase_iff,he,Ne.symm hh]

theorem walkLinear (hg : bounded G d) (f g : V → ℂ) (a : ℂ) (x : V) :
    walkOp G d (fun y => f y - a * g y) x = walkOp G d f x - a * walkOp G d g x := by
  have := (hg x).1.fintype
  simp only [walkOp,tsum_fintype,Finset.sum_sub_distrib,← Finset.mul_sum,sub_div,mul_div_assoc]

theorem removedRow (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) {i j : V}
    (hne : i ≠ j) (x : V) :
    green (outside G {j}) d z i x =
      green G d z i x - green G d z i j / green G d z j j * green G d z j x := by
  let u := green G d z i
  let v := green G d z j
  let a := u j / v j
  let f := fun y => u y - a * v y
  have h0 : f j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (u j) (greenDiagNZ hg hz j)).symm
  have hs : sqSum f := (sq_iff _).mp (((sq_iff u).mpr (rowExists hg hz i).1).sub
    (((sq_iff v).mpr (rowExists hg hz j).1).const_smul a))
  have hsub : outside G {j} ≤ G := fun _ _ e => (erase_iff.mp e).2.2
  suffices h : resolventRow (outside G {j}) d z i f from
    congrFun (rowUnique (boundedSub hg hsub) hz h) x
  refine ⟨hs,fun y => ?_⟩
  change walkOp (outside G {j}) d f y - z*f y = _
  rw [zeroRemoved d f j y h0]
  by_cases hy : j = y
  · subst y
    simp [h0,hne]
  · have hu : walkOp G d u y - z*u y = if i = y then 1 else 0 := resolveStep hg hz i y
    have hv : walkOp G d v y - z*v y = 0 := by simpa [hy] using resolveStep hg hz j y
    simp only [hy,ite_false,f,walkLinear hg]
    linear_combination hu - a * hv

theorem removedEstimate (hg : bounded G d) {z : ℂ} (hz : 0 < z.im) (x : V)
    {i j : V} (hij : G.Adj i j) (he : ‖green G d z i j‖ ≤ ‖green G d z j j‖) :
    ‖green (outside G {j}) d z i x‖^2 ≤ 2 * (‖green G d z x i‖^2 + ‖green G d z x j‖^2) := by
  have hr : ‖green G d z i j / green G d z j j‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (greenDiagNZ hg hz j))).mpr he
  rw [removedRow hg hz hij.ne, greenSymm hg hz x i, greenSymm hg hz x j]
  let a := green G d z i x
  let b := green G d z j x
  let c := green G d z i j / green G d z j j
  have hh : ‖a - c * b‖ ≤ ‖a‖ + ‖b‖ := by
    apply le_trans (norm_sub_le _ _)
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg b) hr)
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])

noncomputable def deletedWeight (G : SimpleGraph V) (d : ℕ) (z : ℂ) (x : V)
    (e : arcs G) : ℝ :=
  if e.val.2 = x then 0 else ‖green (outside G {e.val.2}) d z e.val.1 x‖^2

theorem isolatedColumn (hg : bounded G d) {z : ℂ} (hz : 0 < z.im)
    {x : V} (h : ¬ ∃ y, G.Adj y x) {y : V} (hy : y ≠ x) :
    green G d z y x = 0 := by
  have hv : G.neighborSet x = ∅ := by
    ext v
    simp only [SimpleGraph.mem_neighborSet,Set.notMem_empty,iff_false]
    exact fun e => h ⟨v,e.symm⟩
  have he := resolveStep hg hz y x
  have hzz : z ≠ 0 := fun e => by simp [e] at hz
  simpa [walkOp,hv,hy,hzz] using he

theorem deletedIsolated (hg : bounded G d) {z : ℂ} (hz : 0 < z.im)
    {x : V} (h : ¬ ∃ y, G.Adj y x) : deletedWeight G d z x = 0 := by
  funext e
  have hij : G.Adj e.val.1 e.val.2 := e.property
  have hi : e.val.1 ≠ x := fun he => h ⟨_,he ▸ hij.symm⟩
  have hj : e.val.2 ≠ x := fun he => h ⟨_,he ▸ hij⟩
  simp [deletedWeight, hj,removedRow hg hz hij.ne,isolatedColumn hg hz h hi,
    isolatedColumn hg hz h hj]

theorem edgeSumSym (hg : bounded G d) (a : V → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hs : Summable a) :
    let F := fun p : V × V => 2 * (edgesOf G a p + edgesOf G a p.swap)
    Summable F ∧ (∑' e : arcs G, F e.val) ≤ 4 * d * ∑' i, a i := by
  obtain ⟨h1,h2⟩ := adjacentSum hg a ha hs
  let F := fun p : V × V => 2 * (edgesOf G a p + edgesOf G a p.swap)
  have h3 : Summable F := (h1.add h1.prod_symm).mul_left (2 : ℝ)
  refine ⟨h3,?_⟩
  have inc : Function.support F ⊆ arcs G := by
    intro p hp
    by_contra hn
    have hn' : ¬ G.Adj p.1 p.2 := hn
    have hn'' : ¬ G.Adj p.2 p.1 := fun h => hn' h.symm
    exact hp (by simp [F,edgesOf,hn',hn''])
  change (∑' e : arcs G, F e.val) ≤ _
  rw [tsum_subtype_eq_of_support_subset inc]
  have hswap : (∑' p : V × V, edgesOf G a p.swap) = ∑' p : V × V, edgesOf G a p :=
    (Equiv.prodComm V V).tsum_eq (edgesOf G a)
  dsimp only [F]
  rw [tsum_mul_left, Summable.tsum_add h1 h1.prod_symm, hswap]
  linarith

theorem deletedTotal (hg : bounded G d) {z : ℂ} (hz : 0 < z.im)
    (h : ∀ e ∈ arcs G, ‖green G d z e.1 e.2‖ ≤ ‖green G d z e.2 e.2‖ ∧
      ‖green G d z e.2 e.2‖ ≤ 2) (x : V) :
    Summable (deletedWeight G d z x) ∧ ∑' e, deletedWeight G d z x e ≤ 8*d/z.im := by
  by_cases hx : ∃ y, G.Adj y x
  · obtain ⟨y,hy⟩ := hx
    let a := fun i => ‖green G d z x i‖^2
    have ha : Summable a := (rowExists hg hz x).1
    let F := fun p : V × V => 2 * (edgesOf G a p + edgesOf G a p.swap)
    obtain ⟨hs,hb⟩ := edgeSumSym hg a (fun _ => sq_nonneg _) ha
    have he : ∀ e : arcs G, deletedWeight G d z x e ≤ F e.val := by
      intro e
      have hij : G.Adj e.val.1 e.val.2 := e.property
      have hle := removedEstimate hg hz x hij (h e.val e.property).1
      simp only [deletedWeight,F,edgesOf,Prod.fst_swap,Prod.snd_swap,hij,hij.symm,ite_true,a]
      split
      · positivity
      · exact hle
    have hf : Summable (fun e : arcs G => F e.val) := hs.subtype _
    have hw : Summable (deletedWeight G d z x) := Summable.of_nonneg_of_le
      (by intro e; unfold deletedWeight; split <;> positivity) he hf
    refine ⟨hw,(hw.tsum_le_tsum he hf).trans (hb.trans ?_)⟩
    have hu : (green G d z x x).im ≤ 2 :=
      (Complex.im_le_norm _).trans (h (y,x) hy).2
    unfold a
    rw [wardEnergy hg hz,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hz.le
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · rw [deletedIsolated hg hz hx]
    exact ⟨summable_zero, by simp only [Pi.zero_apply,tsum_zero]; positivity⟩

/- Lemma 14.5. Use a common graph and identify the two resolvents before
   transporting the bound on the sum over oriented edges. -/

variable {nb : V → Finset V} {S : Set V} {z : ℂ}

def ListsNeighbors (G : SimpleGraph V) (nb : V → Finset V) : Prop :=
  ∀ i j, G.Adj i j ↔ j ∈ nb i

theorem ListsNeighbors.set_eq (hn : ListsNeighbors G nb) (i : V) :
    G.neighborSet i = (nb i : Set V) := by
  ext j
  exact hn i j

theorem ListsNeighbors.avg (hn : ListsNeighbors G nb) (f : V → ℂ) (i : V) (d : ℕ) :
    walkOp G d f i = (∑ j ∈ nb i, f j) / (Real.sqrt ((d : ℝ)-1) : ℂ) := by
  unfold walkOp scale
  rw [hn.set_eq i,tsum_subtype]
  congr 1
  rw [tsum_eq_sum (s:=nb i) (fun j hj => Set.indicator_of_notMem hj _)]
  exact Finset.sum_congr rfl (fun j hj => Set.indicator_of_mem hj _)

theorem keepSub (G : SimpleGraph V) (S : Set V) : keep G S ≤ G :=
  fun _ _ e => (keep_iff.mp e).2.2

theorem keepWalk (G : SimpleGraph V) (d : ℕ) (f : V → ℂ) (x : V)
    (hf : ∀ y ∉ S, f y = 0) :
    walkOp (keep G S) d f x = if x ∈ S then walkOp G d f x else 0 := by
  unfold walkOp
  rw [tsum_subtype,tsum_subtype]
  split
  · rename_i hx
    congr 1
    apply tsum_congr
    intro y
    by_cases hy : y ∈ S
    · simp [Set.indicator,keep_iff,hx,hy]
    · simp [Set.indicator,keep_iff,hx,hy,hf y hy]
  · rename_i hx
    have he : (keep G S).neighborSet x = ∅ := by ext; simp [keep_iff,hx]
    simp [he]

noncomputable def restrictedGreen (G : SimpleGraph V) (d : ℕ) (z : ℂ)
    (S : Set V) (i : V) : V → ℂ := if i ∈ S then green (keep G S) d z i else 0

theorem wardCanonical (hg : bounded G d) (hn : ListsNeighbors G nb)
    (hz : 0 < z.im) (S : Set V) (F : V → V → ℂ) :
    Audit.A11319s39.wardGreenRows V d nb z S F ↔ F = restrictedGreen G d z S := by
  have hh := boundedSub hg (keepSub G S)
  constructor
  · intro hF
    funext i
    unfold restrictedGreen
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      symm
      apply rowUnique hh hz
      refine ⟨(hF i).1, fun j => ?_⟩
      have hf : ∀ k ∉ S, F i k = 0 := fun k hk => ((hF i).2 k).1 (Or.inr hk)
      change walkOp (keep G S) d (F i) j - z * F i j = _
      rw [keepWalk G d (F i) j hf]
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj,hn.avg]
        exact ((hF i).2 j).2 hi hj
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [hj,hf j hj,hij]
    · rw [ite_eq_right hi]
      funext j
      exact ((hF i).2 j).1 (Or.inl hi)
  · rintro rfl i
    by_cases hi : i ∈ S
    · have hf : ∀ j ∉ S, green (keep G S) d z i j = 0 := by
        intro j hj
        have hiso : ¬ ∃ k, (keep G S).Adj k j := by
          rintro ⟨k,hk⟩
          exact hj (keep_iff.mp hk).2.1
        exact isolatedColumn hh hz hiso (fun he => hj (he ▸ hi))
      simp only [restrictedGreen,hi,ite_true]
      refine ⟨(rowExists hh hz i).1,fun j => ⟨?_,?_⟩⟩
      · exact fun h => hf j (by tauto)
      · intro _ hj
        have hr := resolveStep hh hz i j
        rw [keepWalk G d _ j hf,ite_eq_left hj,hn.avg] at hr
        exact hr
    · simp [restrictedGreen,hi]

theorem wardFull (hg : bounded G d) (hn : ListsNeighbors G nb)
    (hz : 0 < z.im) (F : V → V → ℂ) :
    Audit.A11319s39.wardGreenRows V d nb z Set.univ F ↔ F = green G d z := by
  have he : keep G Set.univ = G := by ext; simp [keep_iff]
  rw [wardCanonical hg hn hz]
  have hfull : restrictedGreen G d z Set.univ = green G d z := by
    funext i
    simp [restrictedGreen,he]
  rw [hfull]

def arcMap (hn : ListsNeighbors G nb) :
    arcs G ≃ {p : V × V // p.2 ∈ nb p.1} where
  toFun e := ⟨e.val,(hn _ _).mp e.property⟩
  invFun e := ⟨e.val,(hn _ _).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def canonicalMinor (G : SimpleGraph V) (d : ℕ) (z : ℂ) (j : V) :=
  restrictedGreen G d z {v | v ≠ j}

theorem entryEq (hg : bounded G d) (hz : 0 < z.im) (hn : ListsNeighbors G nb)
    (x : V) (e : arcs G) :
    deletedWeight G d z x e =
      ‖canonicalMinor G d z (arcMap hn e).val.2 (arcMap hn e).val.1 x‖ ^ 2 := by
  have he : G.Adj e.val.1 e.val.2 := e.property
  have hj : e.val.1 ≠ e.val.2 := he.ne
  have heq : canonicalMinor G d z e.val.2 e.val.1 = green (outside G {e.val.2}) d z e.val.1 :=
    ite_eq_left (show e.val.1 ∈ {v | v ≠ e.val.2} from hj)
  change deletedWeight G d z x e = ‖canonicalMinor G d z e.val.2 e.val.1 x‖ ^ 2
  rw [heq,deletedWeight]
  split
  · rename_i hx
    subst x
    have hiso : ¬ ∃ y, (outside G {e.val.2}).Adj y e.val.2 := by
      rintro ⟨y,hy⟩
      exact (erase_iff.mp hy).2.1 rfl
    have hs : outside G {e.val.2} ≤ G := keepSub G _
    rw [isolatedColumn (boundedSub hg hs) hz hiso hj]
    simp
  · rfl

theorem matchSums (hg : bounded G d) (hz : 0 < z.im) (hn : ListsNeighbors G nb)
    (x : V) :
    (Summable (deletedWeight G d z x) ∧
        ∑' e, deletedWeight G d z x e ≤ 8 * (d : ℝ) / z.im) ↔
      ∃ s : ℝ,
        HasSum (fun e : {p : V × V // p.2 ∈ nb p.1} =>
          ‖canonicalMinor G d z e.val.2 e.val.1 x‖ ^ 2) s ∧
        s ≤ 8 * (d : ℝ) / z.im := by
  let F := fun e : {p : V × V // p.2 ∈ nb p.1} =>
      ‖canonicalMinor G d z e.val.2 e.val.1 x‖ ^ 2
  have he : deletedWeight G d z x = F ∘ arcMap hn := funext (entryEq hg hz hn x)
  rw [he]
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨_,(arcMap hn).hasSum_iff.mp h.hasSum,hb⟩
  · rintro ⟨s,h,hb⟩
    have hs : HasSum (F ∘ arcMap hn) s := (arcMap hn).hasSum_iff.mpr h
    exact ⟨hs.summable, hs.tsum_eq.trans_le hb⟩

theorem degreeFloor {ω : ℕ} (hw : 8 ≤ ω)
    (hd : ((ω : ℝ)+1)*2^(2*ω+45) ≤ Real.sqrt ((d : ℝ)-1)) : 3 ≤ d := by
  have hw' : (8 : ℝ) ≤ ω := by exact_mod_cast hw
  have ht : (1 : ℝ) ≤ 2 ^ (2*ω+45) := one_le_pow₀ (by norm_num)
  by_contra! hs
  have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
  have hr : Real.sqrt ((d : ℝ)-1) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  nlinarith

/-- Identify the full and deleted resolvents by uniqueness of square-summable rows.
    The other statement retains the standing degree condition. Below that range,
    the direct Ward estimate supplies the extra cases in the first statement. -/
theorem solution : Audit.A11319.claim_39 ↔ Audit.A11319s39.claim_1 := by
  constructor
  · intro h V d ω nb z F M hw hd hn hs hz hF hM hbound x
    let G : SimpleGraph V := SimpleGraph.fromRel (fun i j => j ∈ nb i)
    have hl : ListsNeighbors G nb := by
      intro i j
      rw [show G = _ from rfl,SimpleGraph.fromRel_adj]
      exact ⟨fun h => h.2.elim id (hs j i).mp,
        fun h => ⟨fun he => (hn i).1 (he ▸ h),Or.inl h⟩⟩
    have hg : bounded G d := by
      intro i
      unfold deg
      rw [hl.set_eq]
      exact ⟨Finset.finite_toSet _,by rw [Set.ncard_coe_finset];exact (hn i).2⟩
    have hf := (wardFull hg hl hz F).mp hF
    have hm : M = canonicalMinor G d z := by
      funext j
      exact (wardCanonical hg hl hz _ (M j)).mp (hM j)
    subst F
    subst M
    apply (matchSums hg hz hl x).mp
    exact h V G d (degreeFloor hw hd) hg z hz
      (fun e he => hbound _ _ ((hl _ _).mp he)) x
  · intro h V G d hd hg z hz hbound x
    by_cases hlarge : (((8 : ℕ) : ℝ)+1)*2^(2*(8 : ℕ)+45) ≤ Real.sqrt ((d : ℝ)-1)
    · let nb := fun i => (hg i).1.toFinset
      have hl : ListsNeighbors G nb := fun i j =>
        (show j ∈ G.neighborSet i ↔ j ∈ nb i from (Set.Finite.mem_toFinset (hg i).1).symm)
      have hn : ∀ i, i ∉ nb i ∧ (nb i).card ≤ d := by
        intro i
        refine ⟨fun hm => ((hl _ _).mpr hm).ne rfl,?_⟩
        have hc := (hg i).2
        unfold deg at hc
        rwa [hl.set_eq,Set.ncard_coe_finset] at hc
      have hs : ∀ i j, j ∈ nb i ↔ i ∈ nb j :=
        fun i j => (hl i j).symm.trans ((G.adj_comm i j).trans (hl j i))
      apply (matchSums hg hz hl x).mpr
      exact h V d 8 nb z (green G d z) (canonicalMinor G d z) le_rfl hlarge hn hs hz
        ((wardFull hg hl hz _).mpr rfl)
        (fun j => (wardCanonical hg hl hz {v | v ≠ j} _).mpr rfl)
        (fun i j hij => hbound (i,j) ((hl i j).mpr hij)) x
    · exact deletedTotal hg hz hbound x

end Sub.S11424
