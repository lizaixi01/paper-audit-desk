import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11455

open Filter Topology
open scoped InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

-- The inverse scalar shrinkage graph, also for complex coefficients by radial extension.
def shGraph (w p : ℝ) (z y : 𝕜) : Prop :=
  (y = 0 ∧ (z = 0 ∨ (p = 1 ∧ ‖z‖ ≤ w / 2))) ∨
  (y ≠ 0 ∧ z = ((1 + w * p / 2 * ‖y‖ ^ (p - 2) : ℝ) : 𝕜) * y)

def shVI (w p : ℝ) (z y : 𝕜) : Prop :=
  ∀ t : 𝕜, ‖y - z‖ ^ 2 + w * ‖y‖ ^ p + ‖y - t‖ ^ 2 ≤ ‖t - z‖ ^ 2 + w * ‖t‖ ^ p

def shStep (b : HilbertBasis ι 𝕜 E) (w : ι → ℝ) (p : ℝ) (z y : E) : Prop :=
  ∀ i, shGraph (w i) p (b.repr z i) (b.repr y i)

def shGood (b : HilbertBasis ι 𝕜 E) (w : ι → ℝ) (p : ℝ) (y : E) : Prop :=
  Summable fun i => w i * ‖b.repr y i‖ ^ p

noncomputable def shCost (b : HilbertBasis ι 𝕜 E) (w : ι → ℝ) (p : ℝ)
    (K : E →L[𝕜] F) (g : F) (y : E) : ℝ :=
  ‖K y - g‖ ^ 2 + ∑' i, w i * ‖b.repr y i‖ ^ p

noncomputable def shArg (K : E →L[𝕜] F) (g : F) (x : E) : E :=
  x + (ContinuousLinearMap.adjoint K) (g - K x)

-- [REPAIR] IMPLICIT_GUARD: Divergent penalties mean +∞. Zero has finite cost. The start is unrestricted.
def shMin (b : HilbertBasis ι 𝕜 E) (w : ι → ℝ) (p : ℝ)
    (K : E →L[𝕜] F) (g : F) (y : E) : Prop :=
  shGood b w p y ∧ ∀ v, shGood b w p v → shCost b w p K g y ≤ shCost b w p K g v

variable {b : HilbertBasis ι 𝕜 E} {w : ι → ℝ} {p c : ℝ}
  {K : E →L[𝕜] F} {g : F} {x y z v : E}

omit [CompleteSpace E] in
theorem sh_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖b.repr x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (b.repr x)
  simpa [Real.rpow_two] using h

theorem sh_scalar_ex {a : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (z : 𝕜) :
    ∃ y, shGraph a p z y := by
  by_cases h : z = 0 ∨ (p = 1 ∧ ‖z‖ ≤ a / 2)
  · exact ⟨0, .inl ⟨rfl, h⟩⟩
  have hz : z ≠ 0 := fun e => h (.inl e)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let f := fun r : ℝ => r + a * p / 2 * r ^ (p - 1)
  have hf : Continuous f :=
    continuous_id.add (continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp)))
  have h0 : f 0 < ‖z‖ := by
    by_cases e : p = 1
    · simpa [f, e] using (lt_of_not_ge fun u => h (.inr ⟨e, u⟩) : a / 2 < ‖z‖)
    · simpa [f, Real.zero_rpow (sub_ne_zero.mpr e)] using norm_pos_iff.mpr hz
  have h1 : ‖z‖ ≤ f ‖z‖ := le_add_of_nonneg_right (by positivity)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (norm_nonneg z) hf.continuousOn
    (show ‖z‖ ∈ Set.Icc (f 0) (f ‖z‖) from ⟨h0.le, h1⟩)
  obtain rfl | hrp := hr.1.eq_or_lt
  · exact (h0.ne he).elim
  let d := 1 + a * p / 2 * r ^ (p - 2)
  have hd : 0 < d := by unfold d; positivity
  have hdk : (d : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hd.ne'
  have heq : d * r = ‖z‖ := by
    rw [← he]
    unfold d f
    rw [add_mul, one_mul, mul_assoc, ← Real.rpow_add_one hrp.ne', show p - 2 + 1 = p - 1 by ring]
  have hn : ‖z / (d : 𝕜)‖ = r := by
    rw [norm_div, RCLike.norm_of_nonneg hd.le, div_eq_iff hd.ne', mul_comm, heq]
  refine ⟨z / (d : 𝕜), .inr ⟨div_ne_zero hz hdk, ?_⟩⟩
  rw [hn]
  exact (mul_div_cancel₀ z hdk).symm

theorem sh_scalar_vi {a : ℝ} {u t : 𝕜} (ha : 0 < a) (hp : 1 ≤ p)
    (h : shGraph a p u t) : shVI a p u t := by
  intro r
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases h with ⟨rfl, rfl | ⟨rfl, hu⟩⟩ | ⟨ht, hu⟩
  · simp [Real.zero_rpow hp0.ne', mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg r) p)]
  · rw [norm_sub_sq_real r u]
    simp only [zero_sub, norm_neg, Real.rpow_one, norm_zero, mul_zero, add_zero]
    linarith only [(real_inner_le_norm r u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg r))]
  · have ht0 := norm_pos_iff.mpr ht
    have hs := one_add_mul_self_le_rpow_one_add (s := ‖r‖ / ‖t‖ - 1)
      (by linarith [div_nonneg (norm_nonneg r) ht0.le]) hp
    rw [show 1 + (‖r‖ / ‖t‖ - 1) = ‖r‖ / ‖t‖ by ring,
      Real.div_rpow (norm_nonneg r) ht0.le, le_div_iff₀ (Real.rpow_pos_of_pos ht0 p)] at hs
    have htang : ‖t‖ ^ p + p * ‖t‖ ^ (p - 2) * (‖r‖ * ‖t‖ - ‖t‖ ^ 2) ≤ ‖r‖ ^ p := by
      refine le_trans (le_of_eq ?_) hs
      rw [Real.rpow_sub ht0, Real.rpow_two]
      field_simp
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm r t)
      (show 0 ≤ a * p * ‖t‖ ^ (p - 2) by positivity)
    rw [← RCLike.real_smul_eq_coe_mul] at hu
    simp only [hu, norm_sub_sq_real, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm r t]
    linarith only [mul_le_mul_of_nonneg_left htang ha.le, hcs]

theorem sh_zero_vi {a : ℝ} {u t : 𝕜} (hp : 1 ≤ p) (h : shVI a p u t) :
    ‖u - t‖ ^ 2 + a * ‖t‖ ^ p + ‖t‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h0 := h 0
  rw [norm_sub_rev t u, sub_zero, zero_sub, norm_neg, norm_zero,
    Real.zero_rpow (by linarith : p ≠ 0), mul_zero, add_zero] at h0
  exact h0

theorem sh_dom {a M : ℝ} {u t : 𝕜} (hc : 0 < c) (ha : c ≤ a)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) (hm : 0 ≤ M) (hw : a * ‖t‖ ^ p ≤ M) (h : shVI a p u t) :
    ‖t‖ ≤ (2 * (1 + M / c) / c) * ‖u - t‖ := by
  have hd : 0 ≤ M / c := div_nonneg hm hc.le
  have hd' : 0 ≤ 1 + M / c := by linarith
  rcases (norm_nonneg t).eq_or_lt with ht|ht
  · rw [← ht]
    exact mul_nonneg (div_nonneg (by linarith) hc.le) (norm_nonneg _)
  have he := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (norm_nonneg t) p)
  have hs : ‖t‖ ^ 2 ≤ (1 + M / c) * ‖t‖ ^ p := by
    rcases le_total ‖t‖ 1 with ha'|ha'
    · have hr := Real.rpow_le_rpow_of_exponent_ge ht ha' hp2
      rw [Real.rpow_two] at hr
      exact hr.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · have hr := Real.rpow_le_rpow_of_exponent_le ha' hp
      rw [Real.rpow_one] at hr
      have hb : ‖t‖ ^ p ≤ M / c := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact he.trans hw)
      rw [sq]
      exact mul_le_mul (by linarith : ‖t‖ ≤ 1 + M / c) hr ht.le hd'
  have htri : ‖u‖ ≤ ‖u - t‖ + ‖t‖ := by
    simpa using (norm_add_le (u - t) t)
  have heb : c * ‖t‖ ^ p ≤ 2 * ‖u - t‖ * ‖t‖ := by
    nlinarith only [he, sh_zero_vi hp h, pow_le_pow_left₀ (norm_nonneg u) htri 2]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_left hs hc.le, mul_le_mul_of_nonneg_left heb hd']

omit [CompleteSpace E] in
theorem sh_step_ex (b : HilbertBasis ι 𝕜 E) (hw : ∀ i, 0 < w i) (hp : 1 ≤ p) (z : E) :
    ∃ y, shStep b w p z y := by
  choose t ht using fun i => sh_scalar_ex (hw i) hp (b.repr z i)
  have hs : Summable fun i => ‖t i‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (sh_sq b z).summable
    have he := sh_zero_vi hp (sh_scalar_vi (hw i) hp (ht i))
    have hpw := mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg (t i)) p)
    linarith only [he, hpw, sq_nonneg ‖b.repr z i - t i‖]
  have hm : Memℓp t 2 := memℓp_gen (by simpa [Real.rpow_two] using hs)
  let y : lp (fun _ : ι => 𝕜) 2 := ⟨t, hm⟩
  refine ⟨b.repr.symm y, fun i => ?_⟩
  rw [b.repr.apply_symm_apply]
  exact ht i

omit [CompleteSpace E] in
theorem sh_vi (hp : 1 ≤ p) (hw : ∀ i, 0 < w i) (h : shStep b w p z y) :
    ∀ i, shVI (w i) p (b.repr z i) (b.repr y i) :=
  fun i => sh_scalar_vi (hw i) hp (h i)

omit [CompleteSpace E] in
theorem sh_closed_vi {u r : ℕ → E} (hp : 1 ≤ p)
    (hu : Tendsto u atTop (𝓝 z)) (hr : Tendsto r atTop (𝓝 y))
    (h : ∀ n i, shVI (w i) p (b.repr (u n) i) (b.repr (r n) i)) :
    ∀ i, shVI (w i) p (b.repr z i) (b.repr y i) := by
  intro i t
  have hcont : Continuous fun v : E => b.repr v i := by
    simp only [HilbertBasis.repr_apply_apply]
    exact continuous_const.inner continuous_id
  have hz := (hcont.tendsto _).comp hu
  have hy := (hcont.tendsto _).comp hr
  have ht : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hpow := ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).tendsto _).comp hy.norm
  exact le_of_tendsto_of_tendsto'
    ((((hy.sub hz).norm.pow 2).add (tendsto_const_nhds.mul hpow)).add ((hy.sub ht).norm.pow 2))
    (((ht.sub hz).norm.pow 2).add tendsto_const_nhds) (fun n => h n i t)

theorem sh_energy (_hp : 1 ≤ p) (hw : ∀ i, 0 < w i)
    (h : ∀ i, shVI (w i) p (b.repr (shArg K g x) i) (b.repr y i))
    (hv : shGood b w p v) :
    shGood b w p y ∧
    shCost b w p K g y + ‖y - v‖ ^ 2 + (1 - ‖K‖ ^ 2) * ‖y - x‖ ^ 2 +
      ‖K x - K v‖ ^ 2 ≤ shCost b w p K g v + ‖x - v‖ ^ 2 := by
  have hd (u t : E) : HasSum (fun i => ‖b.repr u i - b.repr t i‖ ^ 2) (‖u - t‖ ^ 2) := by
    simpa only [map_sub, lp.coeFn_sub, Pi.sub_apply] using sh_sq b (u - t)
  unfold shGood at hv
  have hr := (hd v (shArg K g x)).add hv.hasSum
  have hy : Summable fun i => w i * ‖b.repr y i‖ ^ p := by
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)) ?_ hr.summable
    intro i
    refine le_trans ?_ (h i (b.repr v i))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨hy, ?_⟩
  have hs := hasSum_le (fun i => h i (b.repr v i))
    (((hd y (shArg K g x)).add hy.hasSum).add (hd y v)) hr
  have he (t : E) : ‖t - shArg K g x‖ ^ 2 =
      ‖t - x‖ ^ 2 + ‖K t - g‖ ^ 2 - ‖K t - K x‖ ^ 2 +
        ‖(ContinuousLinearMap.adjoint K) (g - K x)‖ ^ 2 - ‖g - K x‖ ^ 2 := by
    rw [shArg, sub_add_eq_sub_sub, norm_sub_sq (𝕜 := 𝕜) (t - x) _,
      ContinuousLinearMap.adjoint_inner_right, map_sub]
    have ha := norm_sub_sq (𝕜 := 𝕜) (K t - K x) (g - K x)
    rw [sub_sub_sub_cancel_right] at ha
    linarith only [ha]
  rw [he y, he v, norm_sub_rev v x, norm_sub_rev (K v) (K x)] at hs
  have hk := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm (y - x)) 2
  rw [map_sub, mul_pow] at hk
  unfold shCost
  linarith only [hs, hk]

theorem sh_mid_scalar (hp : 1 ≤ p) (u v : 𝕜) :
    let a := ‖(2 : 𝕜)⁻¹ • (u + v)‖ ^ p
    let d := (2 : ℝ)⁻¹ * (‖u‖ ^ p + ‖v‖ ^ p)
    a ≤ d ∧ (1 < p → u ≠ v → a < d) := by
  dsimp only
  have ht : 0 < (2 : ℝ)⁻¹ := by norm_num
  have hj := (convexOn_rpow hp).2 (norm_nonneg u) (norm_nonneg v) ht.le ht.le (by norm_num)
  have hn : ‖(2 : 𝕜)⁻¹ • (u + v)‖ ≤ (2 : ℝ)⁻¹ * (‖u‖ + ‖v‖) := by
    rw [norm_smul, norm_inv, RCLike.norm_two]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le
  have hr := Real.rpow_le_rpow (norm_nonneg _) hn (zero_le_one.trans hp)
  simp only [smul_eq_mul, ← mul_add] at hj
  refine ⟨hr.trans hj, fun hq h => ?_⟩
  by_cases e : ‖u‖ = ‖v‖
  · refine lt_of_lt_of_le (Real.rpow_lt_rpow (norm_nonneg _) ?_ (zero_lt_one.trans hq)) hj
    rw [norm_smul, norm_inv, RCLike.norm_two]
    refine mul_lt_mul_of_pos_left ?_ ht
    refine lt_of_pow_lt_pow_left₀ 2 (add_nonneg (norm_nonneg u) (norm_nonneg v)) ?_
    have hl := parallelogram_law_with_norm 𝕜 u v
    rw [e] at hl ⊢
    linarith only [hl, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  · refine hr.trans_lt ?_
    simpa only [smul_eq_mul, ← mul_add] using
      (strictConvexOn_rpow hq).2 (norm_nonneg u) (norm_nonneg v) e ht ht (by norm_num)

omit [CompleteSpace E] [CompleteSpace F] in
theorem sh_mid_aux (hw : ∀ i, 0 < w i) (hp : 1 ≤ p) (hx : shGood b w p x)
    (hy : shGood b w p y) (K : E →L[𝕜] F) (g : F) :
    ∃ m : E, shGood b w p m ∧
      4 * shCost b w p K g m + ‖K x - K y‖ ^ 2 ≤ 2 * (shCost b w p K g x + shCost b w p K g y) ∧
      (1 < p → 2 * (shCost b w p K g x + shCost b w p K g y) ≤ 4 * shCost b w p K g m → x = y) := by
  let m := (2 : 𝕜)⁻¹ • (x + y)
  have he := parallelogram_law_with_norm 𝕜 (K x - g) (K y - g)
  have hd : (2 : 𝕜) • (K m - g) = K x - g + (K y - g) := by
    unfold m
    rw [map_smul, map_add, smul_sub, smul_inv_smul₀ (by norm_num : (2 : 𝕜) ≠ 0),
      two_smul, sub_add_sub_comm]
  rw [← hd, norm_smul, RCLike.norm_two, sub_sub_sub_cancel_right] at he
  let f := fun z : E => fun i => w i * ‖b.repr z i‖ ^ p
  let d := fun i => (2 : ℝ)⁻¹ * (f x i + f y i)
  have hi (i : ι) : f m i ≤ d i ∧ (1 < p → b.repr x i ≠ b.repr y i → f m i < d i) := by
    have h := sh_mid_scalar hp (b.repr x i) (b.repr y i)
    dsimp only [d, f, m]
    rw [map_smul, map_add, ← mul_add, mul_left_comm (2 : ℝ)⁻¹]
    exact ⟨mul_le_mul_of_nonneg_left h.1 (hw i).le, fun hq hne =>
      mul_lt_mul_of_pos_left (h.2 hq hne) (hw i)⟩
  change Summable (f x) at hx
  change Summable (f y) at hy
  have hs : Summable d := (hx.add hy).mul_left _
  have hle : f m ≤ d := fun i => (hi i).1
  have hm : Summable (f m) := .of_nonneg_of_le
    (fun i => mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)) hle hs
  have ht : ∑' i, d i = (2 : ℝ)⁻¹ * ((∑' i, f x i) + ∑' i, f y i) := by
    rw [← hx.tsum_add hy, ← tsum_mul_left]
  refine ⟨m, hm, ?_, ?_⟩
  · have hu := hm.tsum_le_tsum hle hs
    unfold shCost
    dsimp only [f] at ht hu
    linarith only [he, ht, hu]
  · intro hq h
    apply b.repr.injective
    apply lp.ext
    funext i
    by_contra hne
    have hu := hm.tsum_lt_tsum hle ((hi i).2 hq hne) hs
    unfold shCost at h
    dsimp only [f] at ht hu
    linarith only [he, ht, hu, h, sq_nonneg ‖K x - K y‖]

omit [CompleteSpace E] [CompleteSpace F] in
theorem sh_mid (hw : ∀ i, 0 < w i) (hp : 1 ≤ p) (hx : shGood b w p x)
    (hy : shGood b w p y) (K : E →L[𝕜] F) (g : F) :
    ∃ m : E, shGood b w p m ∧
      4 * shCost b w p K g m + ‖K x - K y‖ ^ 2 ≤ 2 * (shCost b w p K g x + shCost b w p K g y) := by
  obtain ⟨m, hm, h, _⟩ := sh_mid_aux hw hp hx hy K g
  exact ⟨m, hm, h⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem sh_min_unique (hw : ∀ i, 0 < w i) (hp : 1 < p ∨ Function.Injective K)
    (hp1 : 1 ≤ p) (hx : shMin b w p K g x) (hy : shMin b w p K g y) : x = y := by
  obtain ⟨m, hm, h, hu⟩ := sh_mid_aux hw hp1 hx.1 hy.1 K g
  rcases hp with hq | hK
  · exact hu hq (by linarith only [hx.2 m hm, hy.2 m hm])
  · apply hK
    by_contra hne
    linarith only [h, hx.2 m hm, hy.2 m hm, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

-- A finite subsum of the limiting nonnegative series captures almost all its mass.
theorem sh_defect {α : Type*} {l : Filter α} {M d : α → ℝ} {A : ℝ}
    {v : ι → ℝ} (q : α → ι → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hM : Tendsto M l (𝓝 A)) (hv : HasSum v A)
    (hs : ∀ n, HasSum (q n) (M n - d n ^ 2)) (hq : ∀ n i, 0 ≤ q n i)
    (ht : ∀ i, Tendsto (fun n => q n i) l (𝓝 (v i))) : Tendsto d l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun n => ha.trans_le (hd n), ?_⟩
  intro ε hε
  have hlim : Tendsto (fun s : Finset ι => ∑ i ∈ s, v i) atTop (𝓝 A) := hv
  obtain ⟨s, h⟩ := (hlim.eventually_const_lt (sub_lt_self A (sq_pos_of_pos hε))).exists
  have hf : Tendsto (fun n => ∑ i ∈ s, q n i) l (𝓝 (∑ i ∈ s, v i)) :=
    tendsto_finsetSum _ fun i _ => ht i
  filter_upwards [(hM.sub hf).eventually_lt_const (sub_lt_comm.1 h)] with n hn
  have hb := sum_le_hasSum s (fun i _ => hq n i) (hs n)
  exact (sq_lt_sq₀ (hd n) hε.le).1 ((le_sub_comm.1 hb).trans_lt hn)

theorem sh_cluster {u r : ℕ → E} {a : E} {C : ℝ} (b : HilbertBasis ι 𝕜 E)
    (hr : Tendsto r atTop (𝓝 a)) (hC : 0 ≤ C)
    (h : ∀ n i, ‖b.repr (u n) i‖ ≤ C * ‖b.repr (r n) i‖) :
    ∃ y : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 y) := by
  obtain ⟨L, hL⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hrL := hr.mono_left hL
  have hr' (i : ι) : Tendsto (fun n => b.repr (r n) i) L (𝓝 (b.repr a i)) := by
    simp only [b.repr_apply_apply]
    exact tendsto_const_nhds.inner hrL
  have hu (i : ι) : ∃ z, Tendsto (fun n => b.repr (u n) i) L (𝓝 z) := by
    let R := C * (‖b.repr a i‖ + 1)
    have hb : ∀ᶠ n in (L : Filter ℕ), b.repr (u n) i ∈ Metric.closedBall (0 : 𝕜) R := by
      filter_upwards [(hr' i).norm.eventually_le_const (lt_add_one _)] with n hn
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (h n i).trans (mul_le_mul_of_nonneg_left hn hC)
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : 𝕜) R).ultrafilter_le_nhds'
      (L.map fun n => b.repr (u n) i) hb
    exact ⟨z, hz⟩
  let K := 2 * C ^ 2
  let q (p : ℕ × ℕ) (i : ι) :=
    K * (‖b.repr (r p.1) i‖ ^ 2 + ‖b.repr (r p.2) i‖ ^ 2) -
      ‖b.repr (u p.1 - u p.2) i‖ ^ 2
  have hc : Cauchy (map u (L : Filter ℕ)) := by
    rw [cauchy_map_iff', Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    have hm := hrL.norm.pow 2
    refine sh_defect q (fun _ => dist_nonneg)
      (((hm.comp tendsto_fst).add (hm.comp tendsto_snd)).const_mul K)
      (((sh_sq b a).add (sh_sq b a)).mul_left K) ?_ ?_ ?_
    · intro p
      simp only [Function.comp_apply, dist_eq_norm]
      exact (((sh_sq b (r p.1)).add (sh_sq b (r p.2))).mul_left K).sub
        (sh_sq b (u p.1 - u p.2))
    · intro p i
      simp only [q, map_sub, lp.coeFn_sub, Pi.sub_apply, sub_nonneg]
      have hn := (norm_sub_le _ _).trans (add_le_add (h p.1 i) (h p.2 i))
      refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (add_sq_le.trans ?_)
      exact le_of_eq (by rw [mul_pow, mul_pow, ← mul_add, ← mul_assoc])
    · intro i
      obtain ⟨z, hz⟩ := hu i
      have hi := (hr' i).norm.pow 2
      have hh := ((hi.comp tendsto_fst).add (hi.comp tendsto_snd)).const_mul K
      simpa only [q, map_sub, lp.coeFn_sub, Pi.sub_apply, Function.comp_apply,
        sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using
        hh.sub (((hz.comp tendsto_fst).sub (hz.comp tendsto_snd)).norm.pow 2)
  obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.1 hc
  exact ⟨y, (hy.mapClusterPt.mono hL).tendsto_subseq⟩

omit [CompleteSpace E] in
theorem sh_vanish {q : ℕ → ℝ} {x : ℕ → E} {l a : ℝ} (ha : 0 < a)
    (hq : Tendsto q atTop (𝓝 l))
    (h : ∀ n, q (n+1) + a * ‖x n - x (n+1)‖ ^ 2 ≤ q n) :
    Tendsto (fun n => x n - x (n+1)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε he => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hq (a * ε ^ 2 / 2) (by positivity)
  simp only [Real.dist_eq, abs_lt] at hN
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  apply (mul_lt_mul_iff_right₀ ha).mp
  linarith only [h n, (hN n hn).2, (hN (n+1) (Nat.le_succ_of_le hn)).1]

omit [CompleteSpace F] in
theorem sh_cauchy {q : ℕ → ℝ} {u : ℕ → F} {l : ℝ} (hq : Tendsto q atTop (𝓝 l))
    (h : ∀ n m, ‖u n - u m‖ ^ 2 ≤ 2 * (q n + q m) - 4 * l) : CauchySeq u := by
  refine Metric.cauchySeq_iff.2 fun ε he => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hq (ε ^ 2 / 4) (by positivity)
  simp only [Real.dist_eq, abs_lt] at hN
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  linarith only [h n m, (hN n hn).2, (hN m hm).2]

theorem sh_opt {q : ℕ → ℝ} {l v : ℝ} (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hl : ∀ n, l ≤ q n) (h : ∀ n, q n + d (n+1) ≤ v + d n) : l ≤ v := by
  by_contra! hv
  obtain ⟨n, hn⟩ := exists_nat_gt (d 0 / (l - v))
  have hb : ∀ m : ℕ, d m + m * (l - v) ≤ d 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hl m, h m]
  linarith only [hb n, hd n, (div_lt_iff₀ (sub_pos.mpr hv)).mp hn]

omit [CompleteSpace E] in
theorem sh_fejer {u : ℕ → E} {φ : ℕ → ℕ}
    (h : Tendsto (fun n => u (φ n + 2)) atTop (𝓝 y))
    (hd : ∀ n, ‖u (n+1) - y‖ ^ 2 ≤ ‖u n - y‖ ^ 2) : Tendsto u atTop (𝓝 y) := by
  have hanti : Antitone (fun n => dist (u n) y) := by
    refine antitone_nat_of_succ_le fun n => ?_
    simp only [dist_eq_norm]
    exact le_of_sq_le_sq (hd n) (norm_nonneg _)
  refine Metric.tendsto_atTop.2 fun ε he => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε he
  exact ⟨φ N + 2, fun n hn => (hanti hn).trans_lt (hN N le_rfl)⟩

omit [CompleteSpace E] in
theorem sh_zero_good (b : HilbertBasis ι 𝕜 E) (w : ι → ℝ) (hp : 1 ≤ p) : shGood b w p 0 := by
  simp [shGood, Real.zero_rpow (by linarith : p ≠ 0)]

theorem sh_decrease (hp : 1 ≤ p) (hw : ∀ i, 0 < w i) (hK : ‖K‖ < 1)
    (h : ∀ i, shVI (w i) p (b.repr (shArg K g x) i) (b.repr y i))
    (hv : shGood b w p v) :
    shCost b w p K g y + ‖y - v‖ ^ 2 ≤ shCost b w p K g v + ‖x - v‖ ^ 2 := by
  have ha : 0 < 1 - ‖K‖ ^ 2 := by nlinarith [norm_nonneg K]
  linarith only [(sh_energy hp hw h hv).2, sq_nonneg ‖K x - K v‖,
    mul_nonneg ha.le (sq_nonneg ‖y - x‖)]

theorem sh_converges (hp : 1 ≤ p) (hp2 : p ≤ 2) (hc : 0 < c) (hcw : ∀ i, c ≤ w i)
    (hK : ‖K‖ < 1) {u : ℕ → E}
    (hstep : ∀ n, shStep b w p (shArg K g (u n)) (u (n+1))) :
    ∃ y, shMin b w p K g y ∧ Tendsto u atTop (𝓝 y) := by
  let t : ℕ → E := fun n => u (n+1)
  let q : ℕ → ℝ := fun n => shCost b w p K g (t n)
  have hw (i : ι) := hc.trans_le (hcw i)
  have hv (n : ℕ) := sh_vi hp hw (hstep n)
  have hg (n : ℕ) : shGood b w p (t n) :=
    (sh_energy hp hw (hv n) (sh_zero_good b w hp)).1
  have hw0 (n : ℕ) (i : ι) : 0 ≤ w i * ‖b.repr (t n) i‖ ^ p :=
    mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hq0 (n : ℕ) : 0 ≤ q n := add_nonneg (sq_nonneg _) (tsum_nonneg (hw0 n))
  have ha : 0 < 1 - ‖K‖ ^ 2 := by nlinarith [norm_nonneg K]
  have hdrop (n : ℕ) :
      q (n+1) + (1 - ‖K‖ ^ 2) * ‖t n - t (n+1)‖ ^ 2 ≤ q n := by
    have h := (sh_energy hp hw (hv (n+1)) (hg n)).2
    change q (n+1) + ‖t (n+1) - t n‖ ^ 2 +
      (1 - ‖K‖ ^ 2) * ‖t (n+1) - t n‖ ^ 2 + ‖K (t n) - K (t n)‖ ^ 2 ≤
      q n + ‖t n - t n‖ ^ 2 at h
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    rw [norm_sub_rev]
    linarith only [h, sq_nonneg ‖t (n+1) - t n‖]
  have hanti : Antitone q := antitone_nat_of_succ_le fun n =>
    (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans (hdrop n)
  let l := ⨅ n, q n
  have hbdd : BddBelow (Set.range q) := ⟨0, Set.forall_mem_range.mpr hq0⟩
  have hq : Tendsto q atTop (𝓝 l) := tendsto_atTop_ciInf hanti hbdd
  have hopt (v : E) (hvg : shGood b w p v) : l ≤ shCost b w p K g v :=
    sh_opt (fun n => ‖u n - v‖ ^ 2) (fun n => sq_nonneg _)
      (fun n => ciInf_le hbdd n) (fun n => sh_decrease hp hw hK (hv n) hvg)
  have hcs : CauchySeq (fun n => K (t n)) := by
    apply sh_cauchy hq
    intro n m
    obtain ⟨v, hv0, hvm⟩ := sh_mid hw hp (hg n) (hg m) K g
    dsimp only [q]
    linarith only [hvm, hopt v hv0]
  obtain ⟨a, hlim⟩ := cauchySeq_tendsto_of_complete hcs
  have hdiff := sh_vanish ha hq hdrop
  let r : ℕ → E := fun n => shArg K g (t n) - t (n+1)
  have hr : Tendsto r atTop (𝓝 ((ContinuousLinearMap.adjoint K) (g - a))) := by
    have hg0 : Tendsto (fun _ : ℕ => g) atTop (𝓝 g) := tendsto_const_nhds
    have hh := ((ContinuousLinearMap.adjoint K).continuous.tendsto _).comp (hg0.sub hlim)
    simpa only [r, shArg, add_sub_right_comm, Function.comp_apply, zero_add] using hdiff.add hh
  have hwq (n : ℕ) (i : ι) : w i * ‖b.repr (t n) i‖ ^ p ≤ q 0 := by
    have hm := hg n
    unfold shGood at hm
    exact (hm.le_tsum i (fun j _ => hw0 n j)).trans
      ((le_add_of_nonneg_left (sq_nonneg ‖K (t n) - g‖)).trans (hanti (Nat.zero_le n)))
  have hC : 0 ≤ 2 * (1 + q 0 / c) / c := by
    have := hq0 0
    positivity
  obtain ⟨y, φ, hφ, hy⟩ := sh_cluster (u := fun n => t (n+1)) b hr hC (by
    intro n i
    simpa only [r, map_sub, lp.coeFn_sub, Pi.sub_apply] using
      sh_dom hc (hcw i) hp hp2 (hq0 0) (hwq (n+1) i) (hv (n+1) i))
  have hprev : Tendsto (fun n => t (φ n)) atTop (𝓝 y) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (hdiff.comp hφ.tendsto_atTop).add hy
  have harg : Continuous (shArg K g) :=
    continuous_id.add ((ContinuousLinearMap.adjoint K).continuous.comp
      (continuous_const.sub K.continuous))
  have hfix := sh_closed_vi (b := b) (w := w) hp ((harg.tendsto _).comp hprev) hy
    (fun n => hv (φ n + 1))
  have hmin : shMin b w p K g y := by
    refine ⟨(sh_energy hp hw hfix (sh_zero_good b w hp)).1, fun v hv0 => ?_⟩
    linarith only [sh_decrease hp hw hK hfix hv0]
  refine ⟨y, hmin, sh_fejer (φ := φ) hy ?_⟩
  intro n
  have hm := hmin.2 (u (n+1)) (hg n)
  linarith only [hm, sh_decrease hp hw hK (hv n) hmin.1]

-- [REPAIR] SAFE_GENERALIZATION: In addition to convergence prove existence from every start explicitly.
def claim_1 : Prop :=
  ∀ (k H J I : Type*) [RCLike k] [NormedAddCommGroup H] [InnerProductSpace k H]
    [CompleteSpace H] [NormedAddCommGroup J] [InnerProductSpace k J] [CompleteSpace J]
    (B : HilbertBasis I k H) (W : I → ℝ) (P : ℝ) (A : H →L[k] J) (G : J),
    ‖A‖ < 1 → 1 ≤ P → P ≤ 2 → (∃ C : ℝ, 0 < C ∧ ∀ i, C ≤ W i) →
    (∀ u₀ : H, ∃ u : ℕ → H, u 0 = u₀ ∧ ∀ n, shStep B W P (shArg A G (u n)) (u (n+1))) ∧
    (∀ u : ℕ → H, (∀ n, shStep B W P (shArg A G (u n)) (u (n+1))) →
      ∃ v, shMin B W P A G v ∧ Tendsto u atTop (𝓝 v)) ∧
    ((1 < P ∨ Function.Injective A) →
      ∃ v, shMin B W P A G v ∧ (∀ d, shMin B W P A G d → d = v) ∧
      ∀ u : ℕ → H, (∀ n, shStep B W P (shArg A G (u n)) (u (n+1))) →
        Tendsto u atTop (𝓝 v))

theorem prove_claim_1 : claim_1 := by
  intro k H J I _ _ _ _ _ _ _ B W P A G hA hP hP2 hw0
  obtain ⟨C, hC, hCW⟩ := hw0
  have hw (i : I) := hC.trans_le (hCW i)
  have hex (u₀ : H) : ∃ u : ℕ → H, u 0 = u₀ ∧
      ∀ n, shStep B W P (shArg A G (u n)) (u (n+1)) := by
    choose S hS using sh_step_ex B hw hP
    let u : ℕ → H := Nat.rec u₀ (fun _ t => S (shArg A G t))
    exact ⟨u, rfl, fun n => hS (shArg A G (u n))⟩
  have hconv := fun (u : ℕ → H) =>
    sh_converges (b := B) (g := G) (u := u) hP hP2 hC hCW hA
  refine ⟨hex, hconv, fun hi => ?_⟩
  obtain ⟨u, _, hu⟩ := hex 0
  obtain ⟨a, ha, _⟩ := hconv u hu
  have huniq (d : H) (hd : shMin B W P A G d) : d = a := sh_min_unique hw hi hP hd ha
  refine ⟨a, ha, huniq, fun r hr => ?_⟩
  obtain ⟨d, hd, ht⟩ := hconv r hr
  rwa [huniq d hd] at ht

end Audit.A11455
