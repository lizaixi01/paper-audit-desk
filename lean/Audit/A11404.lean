import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11404

noncomputable def mObj {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (q : ℝ) (x y : E) : ℝ :=
  f y + q / 2 * ‖y - x‖ ^ 2

def mWeak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (ρ : ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun y => f y + ρ / 2 * ‖y‖ ^ 2)

noncomputable def mPoint {E : Type*} [NormedAddCommGroup E] (C : Set E)
    (f : E → ℝ) (q : ℝ) (x : E) : E :=
  Classical.epsilon (fun y => y ∈ C ∧ ∀ z ∈ C, mObj f q x y ≤ mObj f q x z)

noncomputable def mEnv {E : Type*} [NormedAddCommGroup E] (C : Set E)
    (f : E → ℝ) (q : ℝ) (x : E) : ℝ := mObj f q x (mPoint C f q x)

noncomputable def mProject {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {W : Set E} (h0 : W.Nonempty) (hc : IsClosed W)
    (hv : Convex ℝ W) (u : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex h0 hc.isComplete hv u)

def mProjection {E : Type*} [NormedAddCommGroup E] (W : Set E) (P : E → E) : Prop :=
  ∀ u, P u ∈ W ∧ ‖u - P u‖ = ⨅ v : W, ‖u - (v : E)‖

theorem m_project_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {W : Set E} (h0 : W.Nonempty) (hc : IsClosed W)
    (hv : Convex ℝ W) : mProjection W (mProject h0 hc hv) :=
  fun u => Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex h0 hc.isComplete hv u)

theorem m_project_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} {P : E → E} (hv : Convex ℝ W) (hp : mProjection W P) : LipschitzWith 1 P := by

  refine lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  obtain ⟨hu, eu⟩ := hp u
  obtain ⟨hv', ev⟩ := hp v
  have a := (norm_eq_iInf_iff_real_inner_le_zero hv hu).mp eu (P v) hv'
  have b := (norm_eq_iInf_iff_real_inner_le_zero hv hv').mp ev (P u) hu
  have d := real_inner_le_norm (u - v) (P u - P v)
  have h : ‖P u - P v‖^2 ≤ ‖u - v‖ * ‖P u - P v‖ := by
    rw [← real_inner_self_eq_norm_sq]
    rw [← neg_sub (P u) (P v), inner_neg_right] at a
    simp only [inner_sub_left] at a b d ⊢
    linarith only [a, b, d]
  by_cases he : ‖P u - P v‖ = 0
  · rw [he]
    exact norm_nonneg _
  rw [sq] at h
  exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))

theorem m_project_fix {E : Type*} [NormedAddCommGroup E] {W : Set E} {P : E → E}
    (hp : mProjection W P) {x : E} (hx : x ∈ W) : P x = x := by
  have hb : BddBelow (Set.range (fun v : W => ‖x - (v : E)‖)) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩
  have h := (hp x).2.le.trans (ciInf_le hb (⟨x,hx⟩ : W))
  have h' : ‖x - P x‖ ≤ 0 := by simpa using h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h' (norm_nonneg _)))).symm

open MeasureTheory

-- [REPAIR] The oracle is defined only on the open neighbourhood in (A2).
-- Its extension is used solely to give pushforwards a total measurable map.
noncomputable def mExt {E Ω : Type*} [Zero E] (U : Set E)
    (G : U → Ω → E) (x : E) (ξ : Ω) : E := by
  classical
  exact if hx : x ∈ U then G ⟨x,hx⟩ ξ else 0

theorem m_ext_meas {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [Zero E]
    {U : Set E} {G : U → Ω → E} (hU : MeasurableSet U)
    (hG : Measurable (fun z : U × Ω => G z.1 z.2)) :
    Measurable (fun z : E × Ω => mExt U G z.1 z.2) := by
  classical
  let V : Set (E × Ω) := Prod.fst ⁻¹' U
  have hm : Measurable (fun z : V => (⟨z.1.1,z.2⟩ : U)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  exact Measurable.dite (hG.comp (hm.prodMk (measurable_snd.comp measurable_subtype_coe)))
    measurable_const (measurable_fst hU)

theorem m_ext_at {E Ω : Type*} [Zero E] {U : Set E} (G : U → Ω → E)
    {x : E} (hx : x ∈ U) : mExt U G x = G ⟨x,hx⟩ := by
  classical
  funext ξ
  simp [mExt,hx]

theorem m_lip_quadratic {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {g : E → F} {K : NNReal} (hg : LipschitzWith K g) :
    ∃ A B : ℝ, ∀ x, |‖g x‖^2| ≤ A + B * ‖x‖^2 := by
  refine ⟨2 * ‖g 0‖^2, 2 * (K:ℝ)^2, ?_⟩
  intro x
  have h := hg.dist_le_mul x 0
  simp only [dist_eq_norm, sub_zero] at h
  have h' : ‖g x‖ ≤ (K:ℝ)*‖x‖ + ‖g 0‖ := by
    linarith only [norm_sub_norm_le (g x) (g 0), h]
  rw [abs_of_nonneg (sq_nonneg _)]
  have hs := pow_le_pow_left₀ (norm_nonneg _) h' 2
  nlinarith only [hs, sq_nonneg ((K:ℝ)*‖x‖ - ‖g 0‖)]

open Set Filter
open scoped Topology


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : Set E} {f : E → ℝ} {ρ q : ℝ}

-- The quadratic in the proximal objective exceeds the weak convexity
-- correction by a strongly convex quadratic and an affine function.
omit [FiniteDimensional ℝ E] in
private theorem mObj_strong (hw : mWeak f ρ) (q : ℝ) (x : E) :
    StrongConvexOn univ (q - ρ) (mObj f q x) := by
  apply strongConvexOn_iff_convex.mpr
  have e (y : E) : mObj f q x y - (q - ρ) / 2 * ‖y‖ ^ 2 =
      (f y + ρ / 2 * ‖y‖ ^ 2) - q * inner ℝ y x + q / 2 * ‖x‖ ^ 2 := by
    rw [mObj, norm_sub_sq_real]
    ring
  refine ⟨convex_univ, ?_⟩
  intro y hy z hz a b ha hb hab
  have h := hw.2 hy hz ha hb hab
  simp only [smul_eq_mul] at h
  change mObj f q x _ - _ ≤ a * (mObj f q x _ - _) + b * (mObj f q x _ - _)
  rw [e, e, e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  obtain rfl := eq_sub_of_add_eq hab
  linarith only [h]

-- On a closed domain a continuous, strongly convex function attains
-- its minimum: its convex remainder has a global affine minorant.
private theorem mObj_existsMin (hC : C.Nonempty) (hc : IsClosed C)
    (hw : mWeak f ρ) (hq : ρ < q) (x : E) :
    ∃ y ∈ C, ∀ z ∈ C, mObj f q x y ≤ mObj f q x z := by
  let F := mObj f q x
  let k := (q - ρ) / 2
  let g := fun y : E => F y - k * ‖y‖ ^ 2
  have hk : 0 < k := half_pos (sub_pos.mpr hq)
  have hg : ConvexOn ℝ univ g := strongConvexOn_iff_convex.mp (mObj_strong hw q x)
  have hgcont : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  have hgadd : F = fun y => g y + k * ‖y‖ ^ 2 := by funext y; dsimp [g]; ring
  have hF : Continuous F := by
    rw [hgadd]
    exact hgcont.add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨l, c, hl, _⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ)
    (mem_univ (0 : E)) (show g 0 - 1 < g 0 by linarith) isClosed_univ
    hgcont.continuousOn.lowerSemicontinuousOn hg
  obtain ⟨u, hu⟩ := hC
  have hco : ∀ᶠ y in cocompact E, F u ≤ F y := by
    have hn : Tendsto (fun y : E => ‖y‖) (cocompact E) atTop := tendsto_norm_cocompact_atTop
    filter_upwards [hn.eventually_ge_atTop 1,
      hn.eventually_ge_atTop ((‖l‖ + |F u - c|) / k)] with y h1 h2
    have hlin := hl ⟨y, mem_univ y⟩
    change l y + c ≤ F y - k * ‖y‖ ^ 2 at hlin
    have hlower : -(‖l‖ * ‖y‖) ≤ l y := by
      have hop := l.le_opNorm y
      rw [Real.norm_eq_abs] at hop
      exact (neg_le_neg hop).trans (neg_abs_le _)
    have hdom := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp h2) (norm_nonneg y)
    have habs := le_mul_of_one_le_right (abs_nonneg (F u - c)) h1
    nlinarith only [hlin, hlower, hdom, habs, le_abs_self (F u - c)]
  obtain ⟨v, hv, hm⟩ := hF.continuousOn.exists_isMinOn' hc hu (hco.filter_mono inf_le_left)
  exact ⟨v, hv, fun z hz => hm hz⟩

theorem mPoint_growth (hC : C.Nonempty) (hc : IsClosed C) (hv : Convex ℝ C)
    (hw : mWeak f ρ) (hq : ρ < q) (x : E) :
    mPoint C f q x ∈ C ∧ ∀ z ∈ C, mObj f q x (mPoint C f q x) +
      (q - ρ) / 2 * ‖z - mPoint C f q x‖ ^ 2 ≤ mObj f q x z := by
  let p := mPoint C f q x
  let F := mObj f q x
  have hp : p ∈ C ∧ ∀ z ∈ C, F p ≤ F z :=
    Classical.epsilon_spec (mObj_existsMin hC hc hw hq x)
  refine ⟨hp.1, ?_⟩
  intro z hz
  let k := (q - ρ) / 2 * ‖z - p‖ ^ 2
  have hs := mObj_strong hw q x
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, F p + (1 - t) * k ≤ F z := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have ht1 : t + (1 - t) = 1 := by ring
    have hmin := hp.2 _ (hv hz hp.1 ht.1.le h1 ht1)
    have hsec := hs.2 (mem_univ z) (mem_univ p) ht.1.le h1 ht1
    change F (t • z + (1 - t) • p) ≤ t * F z + (1 - t) * F p - t * (1 - t) * k at hsec
    apply le_of_mul_le_mul_left _ ht.1
    nlinarith only [hmin, hsec]
  have hct : Continuous (fun t : ℝ => F p + (1 - t) * k) :=
    continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const)
  have hlim := hct.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
    𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  simpa only [sub_zero, one_mul] using le_of_tendsto hlim hb

open scoped Topology



def mGrowth (C : Set E) (f : E → ℝ) (q ρ : ℝ) : Prop :=
  ∀ x : E, mPoint C f q x ∈ C ∧ ∀ z ∈ C,
    mObj f q x (mPoint C f q x) + (q-ρ)/2 * ‖z-mPoint C f q x‖^2 ≤ mObj f q x z

omit [FiniteDimensional ℝ E] in
theorem m_obj_delta (f : E → ℝ) (q : ℝ) (x y z : E) :
    mObj f q y z = mObj f q x z + inner ℝ (q • (x-z)) (y-x) + q/2 * ‖y-x‖^2 := by
  simp only [mObj, real_inner_smul_left, norm_sub_sq_real, inner_sub_left,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
  ring

omit [FiniteDimensional ℝ E] in
theorem m_point_bound (hq : 0 < q) (hgap : ρ < q) (hg : mGrowth C f q ρ) (x y : E) :
    ‖mPoint C f q y - mPoint C f q x‖ ≤ q/(q-ρ) * ‖y-x‖ := by
  let P := mPoint C f q
  have a := (hg x).2 (P y) (hg y).1
  have b := (hg y).2 (P x) (hg x).1
  change mObj f q x (P x) + _ * ‖P y-P x‖^2 ≤ mObj f q x (P y) at a
  change mObj f q y (P y) + _ * ‖P x-P y‖^2 ≤ mObj f q y (P x) at b
  rw [m_obj_delta f q x y (P y), m_obj_delta f q x y (P x), norm_sub_rev (P x) (P y)] at b
  have hstrong : (q-ρ) * ‖P y-P x‖^2 ≤ q * inner ℝ (P y-P x) (y-x) := by
    simp only [real_inner_smul_left, inner_sub_left] at b ⊢
    linarith only [a,b]
  have hinner := hstrong.trans (mul_le_mul_of_nonneg_left
    (real_inner_le_norm (P y-P x) (y-x)) hq.le)
  change ‖P y-P x‖ ≤ _
  by_cases hz : ‖P y-P x‖ = 0
  · rw [hz]
    exact mul_nonneg (div_nonneg hq.le (sub_pos.mpr hgap).le) (norm_nonneg _)
  have hp := lt_of_le_of_ne (norm_nonneg (P y-P x)) (Ne.symm hz)
  have hh : (q-ρ) * ‖P y-P x‖ ≤ q * ‖y-x‖ :=
    le_of_mul_le_mul_right (show ((q-ρ)*‖P y-P x‖)*‖P y-P x‖ ≤
      (q*‖y-x‖)*‖P y-P x‖ by linarith only [hinner]) hp
  calc
    ‖P y-P x‖ ≤ (q*‖y-x‖)/(q-ρ) := (le_div_iff₀ (sub_pos.mpr hgap)).2 (by linarith only [hh])
    _ = _ := by ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem m_env_le_obj (hgap : ρ < q) (hg : mGrowth C f q ρ) (x : E) {z : E} (hz : z ∈ C) :
    mEnv C f q x ≤ mObj f q x z := by
  apply le_trans _ ((hg x).2 z hz)
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem m_env_remainder (hq : 0 < q) (hgap : ρ < q) (hg : mGrowth C f q ρ) (x y : E) :
    |mEnv C f q y - mEnv C f q x - inner ℝ (q • (x-mPoint C f q x)) (y-x)| ≤
      (q/2 + q*(q/(q-ρ))) * ‖y-x‖^2 := by
  let P := mPoint C f q
  have hu := m_env_le_obj hgap hg y (hg x).1
  rw [m_obj_delta f q x y (P x)] at hu
  have hl := m_env_le_obj hgap hg x (hg y).1
  have he : mEnv C f q y = mObj f q x (P y) +
      inner ℝ (q • (x-P y)) (y-x) + q/2*‖y-x‖^2 := m_obj_delta f q x y (P y)
  change mEnv C f q y ≤ mEnv C f q x + inner ℝ (q • (x-P x)) (y-x) + q/2*‖y-x‖^2 at hu
  have hi := mul_le_mul_of_nonneg_left
    ((real_inner_le_norm (P y-P x) (y-x)).trans
      (mul_le_mul_of_nonneg_right (m_point_bound hq hgap hg x y) (norm_nonneg _))) hq.le
  have hr := mul_nonneg (mul_nonneg hq.le (div_nonneg hq.le (sub_pos.mpr hgap).le)) (sq_nonneg ‖y-x‖)
  have hs := mul_nonneg hq.le (sq_nonneg ‖y-x‖)
  change mEnv C f q x ≤ mObj f q x (P y) at hl
  change |mEnv C f q y - mEnv C f q x - inner ℝ (q • (x-P x)) (y-x)| ≤ _
  simp only [real_inner_smul_left, inner_sub_left] at hu he hi ⊢
  exact abs_le.mpr ⟨by linarith only [he,hl,hi,hs], by linarith only [hu,hr]⟩

theorem m_hasGradientAt (hq : 0 < q) (hgap : ρ < q) (hg : mGrowth C f q ρ) (x : E) :
    HasGradientAt (mEnv C f q) (q • (x-mPoint C f q x)) x := by
  apply hasGradientAt_iff_isLittleO.mpr
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_sub_sub x (m := 2) (by decide))
  refine Asymptotics.isBigO_of_le' (𝓝 x) (c := q/2 + q*(q/(q-ρ))) (fun y => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y-x‖)] using m_env_remainder hq hgap hg x y

theorem m_gradient (hq : 0 < q) (hgap : ρ < q) (hg : mGrowth C f q ρ) (x : E) :
    gradient (mEnv C f q) x = q • (x-mPoint C f q x) :=
  (m_hasGradientAt hq hgap hg x).gradient

theorem m_grad_lipschitz (hq : 0 < q) (hgap : ρ < q) (hg : mGrowth C f q ρ) :
    ∃ K : NNReal, LipschitzWith K (gradient (mEnv C f q)) := by
  let k : ℝ := q/(q-ρ)
  have hk : 0 ≤ k := div_nonneg hq.le (sub_pos.mpr hgap).le
  refine ⟨⟨q*(1+k), mul_nonneg hq.le (by linarith)⟩, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro u v
  simp only [dist_eq_norm, m_gradient hq hgap hg, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hq]
  rw [show (u-mPoint C f q u)-(v-mPoint C f q v) = (u-v)-(mPoint C f q u-mPoint C f q v) by abel]
  have hh : ‖(u-v)-(mPoint C f q u-mPoint C f q v)‖ ≤ ‖u-v‖ + k*‖u-v‖ :=
    (norm_sub_le _ _).trans (add_le_add_right (m_point_bound hq hgap hg v u) _)
  change q * ‖(u-v)-(mPoint C f q u-mPoint C f q v)‖ ≤ (q*(1+k))*‖u-v‖
  linarith only [mul_le_mul_of_nonneg_left hh hq.le]

omit [FiniteDimensional ℝ E] in
theorem m_env_quadratic (hq : 0 < q) (hgap : ρ < q) (hg : mGrowth C f q ρ) :
    ∃ A B : ℝ, ∀ x : E, |mEnv C f q x| ≤ A + B * ‖x‖^2 := by
  let v := q • ((0 : E) - mPoint C f q 0)
  let k := q/2 + q*(q/(q-ρ))
  refine ⟨|mEnv C f q 0| + ‖v‖^2/2, k+1/2, fun x => ?_⟩
  have hr := m_env_remainder hq hgap hg 0 x
  rw [sub_zero] at hr
  change |mEnv C f q x-mEnv C f q 0-inner ℝ v x| ≤ k*‖x‖^2 at hr
  have hi : |inner ℝ v x| ≤ ‖v‖ * ‖x‖ := by
    simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) v x)
  have hy := sq_nonneg (‖v‖-‖x‖)
  obtain ⟨h1,h2⟩ := abs_le.mp hr
  obtain ⟨h3,h4⟩ := abs_le.mp hi
  exact abs_le.mpr ⟨by nlinarith only [h1,h3,neg_abs_le (mEnv C f q 0),hy],
    by nlinarith only [h2,h4,le_abs_self (mEnv C f q 0),hy]⟩

open MeasureTheory

-- On a finite measure space a Lipschitz map may also have a nonzero value at zero.
theorem m_lip_memLp {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Ω} [IsFiniteMeasure μ] {K : NNReal}
    {P : E → F} {v : Ω → E} (hP : LipschitzWith K P) (hv : MemLp v 2 μ) :
    MemLp (fun ξ => P (v ξ)) 2 μ := by
  let Q := fun z => P z - P 0
  have hQ : LipschitzWith K Q := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro u w
    simpa only [Q, dist_eq_norm, sub_sub_sub_cancel_right] using hP.dist_le_mul u w
  have hQ0 : Q 0 = 0 := sub_self _
  have h := (hQ.comp_memLp hQ0 hv).add (memLp_const (P 0))
  simpa only [Pi.add_def, Function.comp_def, Q, sub_add_cancel] using h

theorem m_quad_integrable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : E → ℝ} {v : Ω → E} {A B : ℝ}
    (hM : Continuous M) (hquad : ∀ z, |M z| ≤ A + B * ‖z‖^2) (hv : MemLp v 2 μ) :
    Integrable (fun ξ => M (v ξ)) μ := by
  have hdom : Integrable (fun ξ => A + B * ‖v ξ‖^2) μ :=
    (integrable_const A).add (hv.norm.integrable_sq.const_mul B)
  apply hdom.mono' (hM.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by simpa only [Real.norm_eq_abs] using hquad (v ξ)

theorem m_step_integrable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ] {M : E → ℝ} {P : E → E}
    {g : Ω → E} {A B : ℝ} (hM : Continuous M) (hquad : ∀ z, |M z| ≤ A + B * ‖z‖^2)
    (hP : LipschitzWith 1 P) (hg : MemLp g 2 μ) (x : E) (a : ℝ) :
    Integrable (fun ξ => M (P (x - a • g ξ))) μ :=
  m_quad_integrable hM hquad (m_lip_memLp hP ((memLp_const x).sub (hg.const_smul a)))

-- Lines 1029–1050. All integrals here are over one fresh oracle draw at x.
theorem m_one_step {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C : Set E} {f : E → ℝ} {P : E → E}
    {g : Ω → E} {x : E} {q ρ a L : ℝ} (hx : x ∈ C)
    (ha : 0 ≤ a) (hq : 0 < q) (hρ : ρ < q)
    (hP : LipschitzWith 1 P) (hfix : ∀ z ∈ C, P z = z)
    (hGrow : ∀ u : E, mPoint C f q u ∈ C ∧ ∀ z ∈ C,
      mObj f q u (mPoint C f q u) + (q - ρ) / 2 * ‖z - mPoint C f q u‖^2 ≤
      mObj f q u z)
    (hGrad : gradient (mEnv C f q) x = q • (x - mPoint C f q x))
    (hg : MemLp g 2 μ) (hL : (∫ ξ, ‖g ξ‖^2 ∂μ) ≤ L^2)
    (hsub : ∀ y ∈ C, f x + inner ℝ (∫ ξ, g ξ ∂μ) (y - x) -
      ρ / 2 * ‖y - x‖^2 ≤ f y)
    (hInt : Integrable (fun ξ => mEnv C f q (P (x - a • g ξ))) μ) :
    (∫ ξ, mEnv C f q (P (x - a • g ξ)) ∂μ) ≤ mEnv C f q x -
      a * (q - ρ) / q * ‖gradient (mEnv C f q) x‖^2 + q * a^2 * L^2 / 2 := by
  let p := mPoint C f q x
  have hp : p ∈ C := (hGrow x).1
  have henv : mEnv C f q x = f p + q / 2 * ‖x - p‖^2 := by
    change f p + q / 2 * ‖p - x‖^2 = _
    rw [norm_sub_rev p x]
  have hpx := (hGrow x).2 x hx
  change f p + q / 2 * ‖p - x‖^2 + (q - ρ) / 2 * ‖x - p‖^2 ≤
    f x + q / 2 * ‖x - x‖^2 at hpx
  rw [norm_sub_rev p x] at hpx
  simp at hpx
  have hs := hsub p hp
  rw [← neg_sub x p, inner_neg_right, norm_neg,
    real_inner_comm (x - p) (∫ ξ, g ξ ∂μ)] at hs
  have hangle : (q - ρ) * ‖x - p‖^2 ≤ inner ℝ (x - p) (∫ ξ, g ξ ∂μ) := by
    linarith only [hpx, hs]
  let B := fun ξ => mEnv C f q x - (q * a) * inner ℝ (x - p) (g ξ) +
    (q * a^2 / 2) * ‖g ξ‖^2
  have hbound (ξ : Ω) : mEnv C f q (P (x - a • g ξ)) ≤ B ξ := by
    let z := P (x - a • g ξ)
    have hz := (hGrow z).2 p hp
    have hm : mEnv C f q z ≤ mObj f q z p :=
      (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ (q - ρ) / 2 by linarith only [hρ])
        (sq_nonneg ‖p - mPoint C f q z‖))).trans hz
    have hd : ‖p - z‖ ≤ ‖x - a • g ξ - p‖ := by
      rw [norm_sub_rev p z]
      simpa only [z, dist_eq_norm, NNReal.coe_one, one_mul, hfix p hp] using
        hP.dist_le_mul (x - a • g ξ) p
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    calc
      mEnv C f q z ≤ mObj f q z p := hm
      _ ≤ f p + q / 2 * ‖x - a • g ξ - p‖^2 := by
        change f p + q / 2 * ‖p - z‖^2 ≤ _
        linarith only [mul_le_mul_of_nonneg_left hd2 (show 0 ≤ q / 2 by positivity)]
      _ = B ξ := by
        dsimp only [B]
        rw [henv, sub_right_comm x (a • g ξ) p, norm_sub_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
        ring
  have hgi := hg.integrable one_le_two
  have hJ : Integrable (fun ξ => (q * a) * inner ℝ (x - p) (g ξ)) μ :=
    (hgi.const_inner (𝕜 := ℝ) (x - p)).const_mul _
  have hN : Integrable (fun ξ => (q * a^2 / 2) * ‖g ξ‖^2) μ :=
    hg.norm.integrable_sq.const_mul _
  have hA : Integrable (fun _ : Ω => mEnv C f q x) μ := integrable_const _
  have hAJ : Integrable (fun ξ => mEnv C f q x - (q * a) * inner ℝ (x - p) (g ξ)) μ :=
    hA.sub hJ
  have hB : Integrable B μ := hAJ.add hN
  have hi := integral_mono hInt hB hbound
  unfold B at hi
  rw [integral_add hAJ hN, integral_sub hA hJ, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner hgi] at hi
  have hinner := mul_le_mul_of_nonneg_left hangle (mul_nonneg hq.le ha)
  have hmoment := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ q * a ^ 2 / 2 by positivity)
  rw [hGrad, norm_smul, Real.norm_eq_abs, abs_of_pos hq]
  change _ ≤ mEnv C f q x - a * (q - ρ) / q * (q * ‖x - p‖)^2 + _
  rw [show a * (q - ρ) / q * (q * ‖x - p‖)^2 =
    (q * a) * ((q - ρ) * ‖x - p‖^2) by field_simp]
  linarith only [hi, hinner, hmoment]

open MeasureTheory

variable {Ep Ωp : Type*} [MeasurableSpace Ωp] [NormedAddCommGroup Ep] [NormedSpace ℝ Ep]
  [MeasurableSpace Ep] [BorelSpace Ep] [SecondCountableTopology Ep]

def mUpdate (P : Ep → Ep) (G : Ep → Ωp → Ep) (a : ℝ) (z : Ep × Ωp) : Ep :=
  P (z.1 - a • G z.1 z.2)

noncomputable def mLaw (μ : Measure Ωp) (P : Ep → Ep) (G : Ep → Ωp → Ep)
    (α : ℕ → ℝ) (x0 : Ep) : ℕ → Measure Ep
  | 0 => Measure.dirac x0
  | t + 1 => ((mLaw μ P G α x0 t).prod μ).map (mUpdate P G (α t))

def mRegular (C : Set Ep) (ν : Measure Ep) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ C) ∧ Integrable (fun x : Ep => ‖x‖^2) ν

theorem m_meas_update {P : Ep → Ep} {G : Ep → Ωp → Ep}
    (hP : Measurable P) (hG : Measurable (fun z : Ep × Ωp => G z.1 z.2)) (a : ℝ) :
    Measurable (mUpdate P G a) :=
  hP.comp (measurable_fst.sub (hG.const_smul a))

-- A fresh independent draw has the product joint law with the previous iterate.
theorem mLaw_of_run {S : Type*} [MeasurableSpace S] (θ : Measure S) [IsProbabilityMeasure θ]
    {μ : Measure Ωp} {P : Ep → Ep} {G : Ep → Ωp → Ep} {α : ℕ → ℝ} {x0 : Ep}
    (X : ℕ → S → Ep) (ξ : ℕ → S → Ωp) (hp : Measurable P)
    (hg : Measurable (fun z : Ep × Ωp => G z.1 z.2)) (h0 : X 0 =ᵐ[θ] fun _ => x0)
    (hm : ∀ t, Measurable (fun s => (X t s, ξ t s)))
    (hind : ∀ t, θ.map (fun s => (X t s, ξ t s)) = (θ.map (X t)).prod μ)
    (hs : ∀ t, X (t+1) =ᵐ[θ] fun s => mUpdate P G (α t) (X t s, ξ t s))
    (t : ℕ) : θ.map (X t) = mLaw μ P G α x0 t := by
  induction t with
  | zero => simpa [mLaw, Measure.map_const] using Measure.map_congr h0
  | succ t ih =>
    rw [Measure.map_congr (hs t)]
    change θ.map ((mUpdate P G (α t)) ∘ (fun s => (X t s, ξ t s))) =
      ((mLaw μ P G α x0 t).prod μ).map (mUpdate P G (α t))
    rw [← Measure.map_map (m_meas_update hp hg _) (hm t), hind t, ih]

omit [NormedSpace ℝ Ep] [BorelSpace Ep] [SecondCountableTopology Ep] in
theorem m_int_growth {ν : Measure Ep} [IsProbabilityMeasure ν] {V : Ep → ℝ}
    (h2 : Integrable (fun x : Ep => ‖x‖^2) ν) (hm : Measurable V)
    (hg : ∃ A B : ℝ, ∀ x, |V x| ≤ A + B * ‖x‖^2) : Integrable V ν := by
  obtain ⟨A, B, h⟩ := hg
  refine ((integrable_const A).add (h2.const_mul B)).mono' hm.aestronglyMeasurable ?_
  exact ae_of_all _ h

omit [NormedSpace ℝ Ep] [SecondCountableTopology Ep] in
theorem m_joint_sq {μ : Measure Ωp} [IsProbabilityMeasure μ] {ν : Measure Ep}
    [IsProbabilityMeasure ν] {C : Set Ep} {G : Ep → Ωp → Ep} {L : ℝ}
    (hν : ∀ᵐ x ∂ν, x ∈ C) (hm : Measurable (fun z : Ep × Ωp => G z.1 z.2))
    (hg : ∀ x ∈ C, Integrable (fun ξ => ‖G x ξ‖^2) μ ∧ (∫ ξ, ‖G x ξ‖^2 ∂μ) ≤ L^2) :
    Integrable (fun z : Ep × Ωp => ‖G z.1 z.2‖^2) (ν.prod μ) := by
  let F : Ep × Ωp → ℝ := fun z => ‖G z.1 z.2‖^2
  have hf : Measurable F := hm.norm.pow_const 2
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  refine ⟨hν.mono (fun x hx => (hg x hx).1), ?_⟩
  apply (integrable_const (L^2)).mono' hf.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards [hν] with x hx
  change ‖∫ y, ‖‖G x y‖^2‖ ∂μ‖ ≤ L^2
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact (hg x hx).2

omit [MeasurableSpace Ωp] [MeasurableSpace Ep] [BorelSpace Ep] [SecondCountableTopology Ep] in
theorem m_update_sq {P : Ep → Ep} (hp : LipschitzWith 1 P)
    (G : Ep → Ωp → Ep) (a : ℝ) (z : Ep × Ωp) :
    ‖mUpdate P G a z‖^2 ≤
      3*‖P 0‖^2 + 3*‖z.1‖^2 + (3*a^2)*‖G z.1 z.2‖^2 := by
  let u := z.1 - a • G z.1 z.2
  have h1 : ‖P u - P 0‖ ≤ ‖u‖ := by simpa [dist_eq_norm] using hp.dist_le_mul u 0
  have h2 : ‖P u‖ ≤ ‖P u - P 0‖ + ‖P 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (P u - P 0) (P 0)
  have h3 : ‖u‖ ≤ ‖z.1‖ + |a| * ‖G z.1 z.2‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, u] using norm_sub_le z.1 (a • G z.1 z.2)
  have h4 : ‖P u‖ ≤ ‖P 0‖ + ‖z.1‖ + |a| * ‖G z.1 z.2‖ := by linarith only [h1,h2,h3]
  change ‖P u‖^2 ≤ _
  have h5 (r s w : ℝ) : (r+s+w)^2 ≤ 3*r^2+3*s^2+3*w^2 := by
    nlinarith only [sq_nonneg (r-s), sq_nonneg (r-w), sq_nonneg (s-w)]
  calc
    _ ≤ (‖P 0‖ + ‖z.1‖ + |a| * ‖G z.1 z.2‖)^2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h4)).2 h4
    _ ≤ _ := (h5 ‖P 0‖ ‖z.1‖ (|a| * ‖G z.1 z.2‖)).trans_eq (by rw [mul_pow, sq_abs, mul_assoc])

theorem m_regular {μ : Measure Ωp} [IsProbabilityMeasure μ] {C : Set Ep}
    {P : Ep → Ep} {G : Ep → Ωp → Ep} {α : ℕ → ℝ} {x0 : Ep} {L : ℝ}
    (h0 : x0 ∈ C) (hC : MeasurableSet C) (hp : LipschitzWith 1 P) (hr : ∀ x, P x ∈ C)
    (hm : Measurable (fun z : Ep × Ωp => G z.1 z.2))
    (hg : ∀ x ∈ C, Integrable (fun ξ => ‖G x ξ‖^2) μ ∧ (∫ ξ, ‖G x ξ‖^2 ∂μ) ≤ L^2)
    (t : ℕ) : mRegular C (mLaw μ P G α x0 t) := by
  induction t with
  | zero =>
    change mRegular C (Measure.dirac x0)
    exact ⟨inferInstance, (ae_dirac_iff hC).2 h0, integrable_dirac (by simp)⟩
  | succ t ih =>
    let ν := mLaw μ P G α x0 t
    let W := mUpdate P G (α t)
    change mRegular C ν at ih
    obtain ⟨hprob, hν, hsq⟩ := ih
    let _ : IsProbabilityMeasure ν := hprob
    have hW : Measurable W := m_meas_update hp.continuous.measurable hm _
    have hnorm : Measurable (fun x : Ep => ‖x‖^2) := measurable_id.norm.pow_const 2
    have hg2 := m_joint_sq hν hm hg
    have hi := ((integrable_const (μ := ν.prod μ) (3*‖P 0‖^2)).add
      ((hsq.comp_fst μ).const_mul 3)).add (hg2.const_mul (3*(α t)^2))
    change mRegular C ((ν.prod μ).map W)
    refine ⟨inferInstance, (ae_map_iff hW.aemeasurable hC).2 (ae_of_all _ fun z => hr _), ?_⟩
    apply (integrable_map_measure hnorm.aestronglyMeasurable hW.aemeasurable).2
    refine hi.mono' (hnorm.comp hW).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simpa only [W, Function.comp_apply, Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)] using
      m_update_sq hp G (α t) z

theorem m_lift {μ : Measure Ωp} [IsProbabilityMeasure μ] {C : Set Ep}
    {P : Ep → Ep} {G : Ep → Ωp → Ep} {α : ℕ → ℝ} {x0 : Ep} {c e : ℝ} {M H : Ep → ℝ}
    (t : ℕ) (hp : Measurable P) (hm : Measurable (fun z : Ep × Ωp => G z.1 z.2))
    (ht : mRegular C (mLaw μ P G α x0 t)) (ht' : mRegular C (mLaw μ P G α x0 (t+1)))
    (hM : Measurable M) (hMg : ∃ A B : ℝ, ∀ x, |M x| ≤ A + B*‖x‖^2)
    (hH : Measurable H) (hHg : ∃ A B : ℝ, ∀ x, |H x| ≤ A + B*‖x‖^2)
    (hs : ∀ x ∈ C, (∫ ξ, M (mUpdate P G (α t) (x,ξ)) ∂μ) ≤ M x - c*H x + e) :
    (∫ x, M x ∂mLaw μ P G α x0 (t+1)) ≤ (∫ x, M x ∂mLaw μ P G α x0 t)
      - c*(∫ x, H x ∂mLaw μ P G α x0 t) + e := by
  let ν := mLaw μ P G α x0 t
  let W := mUpdate P G (α t)
  let _ : IsProbabilityMeasure ν := ht.1
  let _ : IsProbabilityMeasure ((ν.prod μ).map W) := ht'.1
  have hW : Measurable W := m_meas_update hp hm _
  have hMt : Integrable M ν := m_int_growth ht.2.2 hM hMg
  have hHt : Integrable H ν := m_int_growth ht.2.2 hH hHg
  have hMs : Integrable M ((ν.prod μ).map W) := m_int_growth ht'.2.2 hM hMg
  have hi : Integrable (fun z => M (W z)) (ν.prod μ) := hMs.comp_measurable hW
  change (∫ x, M x ∂(ν.prod μ).map W) ≤ (∫ x, M x ∂ν) - c*(∫ x, H x ∂ν) + e
  rw [integral_map hW.aemeasurable hM.aestronglyMeasurable, integral_prod _ hi]
  calc
    _ ≤ ∫ x, (M x - c * H x + e) ∂ν := integral_mono_ae hi.integral_prod_left
      ((hMt.sub (hHt.const_mul c)).add (integrable_const e)) (ht.2.1.mono (fun x hx => hs x hx))
    _ = _ := by
      have hm' : Integrable (fun x => c * H x) ν := hHt.const_mul c
      have hs' : Integrable (fun x => M x - c * H x) ν := hMt.sub hm'
      rw [integral_add hs' (integrable_const e), integral_sub hMt hm', integral_const_mul]
      simp

open MeasureTheory

def mSum (a : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ Finset.range (T+1), a t

-- [REPAIR] Lines 986–987 prescribe a separate draw of the index. Lines
-- 1059–1066 average over the trajectory with this independent draw.
-- The tagged component carries the original law at the chosen time.
noncomputable def mPick {E : Type*} [MeasurableSpace E] (ν : ℕ → Measure E)
    (a : ℕ → ℝ) (T : ℕ) : Measure (ℕ × E) :=
  ∑ t ∈ Finset.range (T+1), ENNReal.ofReal (a t / mSum a T) •
    (ν t).map (fun x => (t,x))

theorem m_pick_probability {E : Type*} [MeasurableSpace E] (ν : ℕ → Measure E)
    (a : ℕ → ℝ) (T : ℕ) (hp : ∀ t, IsProbabilityMeasure (ν t))
    (ha : ∀ t, 0 ≤ a t) (hs : 0 < mSum a T) : IsProbabilityMeasure (mPick ν a T) := by
  classical
  constructor
  unfold mPick
  rw [sum_apply]
  have hm (t : ℕ) : ((ν t).map (fun x => (t,x))) Set.univ = 1 := by
    let _ := hp t
    have ht : Measurable (fun x : E => (t,x)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply ht MeasurableSet.univ]
    simp
  simp only [smul_apply, smul_eq_mul, hm, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (ha i) hs.le),
    ← Finset.sum_div]
  change ENNReal.ofReal (mSum a T / mSum a T) = 1
  simp [hs.ne']

theorem m_pick_slice {E : Type*} [MeasurableSpace E] (ν : ℕ → Measure E)
    (a : ℕ → ℝ) (T k : ℕ) (hk : k ≤ T) (B : Set E) (hB : MeasurableSet B) :
    mPick ν a T (({k} : Set ℕ) ×ˢ B) = ENNReal.ofReal (a k / mSum a T) * ν k B := by
  classical
  have htag (t : ℕ) : Measurable (fun x : E => (t,x)) := measurable_const.prodMk measurable_id
  have hrect := (measurableSet_singleton k).prod hB
  unfold mPick
  rw [sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · have he : (fun x : E => (k,x)) ⁻¹' (({k} : Set ℕ) ×ˢ B) = B := by ext x; simp
    rw [smul_apply, smul_eq_mul, Measure.map_apply (htag k) hrect, he]
  · intro t _ hne
    simp only [smul_apply, smul_eq_mul, Measure.map_apply (htag t) hrect]
    have he : (fun x : E => (t,x)) ⁻¹' (({k} : Set ℕ) ×ˢ B) = ∅ := by
      ext x
      simp [hne]
    simp [he]

theorem m_pick_expect {E : Type*} [MeasurableSpace E] (ν : ℕ → Measure E)
    (a : ℕ → ℝ) (T : ℕ) {H : E → ℝ} (hH : Measurable H)
    (hi : ∀ t, Integrable H (ν t)) (ha : ∀ t, 0 ≤ a t) (hs : 0 < mSum a T) :
    (∫ z, H z.2 ∂mPick ν a T) = mSum (fun t => a t * ∫ x, H x ∂ν t) T / mSum a T := by
  have hm (t : ℕ) : Measurable (fun x : E => (t,x)) := measurable_const.prodMk measurable_id
  have hv : Measurable (fun z : ℕ × E => H z.2) := hH.comp measurable_snd
  have hj (t : ℕ) : Integrable (fun z : ℕ × E => H z.2) ((ν t).map (fun x => (t,x))) :=
    (integrable_map_measure hv.aestronglyMeasurable (hm t).aemeasurable).2 (hi t)
  unfold mPick
  rw [integral_finsetSum_measure (fun t _ => (hj t).smul_measure ENNReal.ofReal_ne_top)]
  unfold mSum at hs ⊢
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [integral_smul_measure, integral_map (hm t).aemeasurable hv.aestronglyMeasurable,
    ENNReal.toReal_ofReal (div_nonneg (ha t) hs.le), smul_eq_mul]
  dsimp only
  ring

-- [REPAIR] Use the telescoped line 1056 directly. The extra q in the
-- denominator of the intermediate line 1061 is absent in the result 1017.
theorem m_telescope {A H a : ℕ → ℝ} {q ρ L lo : ℝ} (T : ℕ)
    (hq : 0 < q) (hr : ρ < q) (hs : 0 < mSum a T) (hlo : lo ≤ A (T+1))
    (hstep : ∀ t, A (t+1) ≤ A t - a t * (q-ρ) / q * H t + q*(a t)^2*L^2/2) :
    mSum (fun t => a t * H t) T / mSum a T ≤
      q / (q - ρ) * ((A 0 - lo + (q*L^2/2) * mSum (fun t => (a t)^2) T) / mSum a T) := by
  have recu (n : ℕ) :
      A n + (q-ρ)/q * (∑ t ∈ Finset.range n, a t * H t) ≤
      A 0 + q*L^2/2 * ∑ t ∈ Finset.range n, (a t)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      linear_combination ih + hstep n
  have h := recu (T+1)
  change A (T+1) + (q-ρ)/q * mSum (fun t => a t * H t) T ≤
    A 0 + q*L^2/2 * mSum (fun t => (a t)^2) T at h
  have he : (q-ρ) * mSum (fun t => a t * H t) T ≤
      q * (A 0 - lo + q*L^2/2 * mSum (fun t => (a t)^2) T) := by
    have h' : (q-ρ)/q * mSum (fun t => a t * H t) T ≤
      A 0 - lo + q*L^2/2 * mSum (fun t => (a t)^2) T := by linarith
    have hh := mul_le_mul_of_nonneg_left h' hq.le
    field_simp [hq.ne'] at hh
    linarith only [hh]
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hs]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [he]

theorem m_const_rate {a : ℕ → ℝ} {γ ρ L V val : ℝ} (T : ℕ) (hγ : 0 < γ)
    (hr : 0 < ρ) (ha : ∀ t ≤ T, a t = γ / Real.sqrt ((T:ℝ)+1))
    (h : val ≤ (2*ρ)/(2*ρ-ρ) *
      ((V + (2*ρ*L^2/2)*mSum (fun t => (a t)^2) T) / mSum a T)) :
    val ≤ 2 * (V + ρ * L^2 * γ^2) / (γ * Real.sqrt ((T:ℝ)+1)) := by
  let s := Real.sqrt ((T:ℝ)+1)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s^2 = (T:ℝ)+1 := Real.sq_sqrt (by positivity)
  have e1 : mSum a T = γ*s := by
    unfold mSum
    calc
      _ = ∑ _t ∈ Finset.range (T+1), γ/s :=
        Finset.sum_congr rfl (fun t ht => ha t (by simpa using Finset.mem_range.mp ht))
      _ = ((T:ℝ)+1)*(γ/s) := by simp [nsmul_eq_mul]
      _ = _ := by rw [← hs2]; field_simp
  have e2 : mSum (fun t => (a t)^2) T = γ^2 := by
    unfold mSum
    calc
      _ = ∑ _t ∈ Finset.range (T+1), (γ/s)^2 := by
        apply Finset.sum_congr rfl
        intro t ht
        exact congrArg (fun v : ℝ => v^2) (ha t (by simpa using Finset.mem_range.mp ht))
      _ = ((T:ℝ)+1)*(γ/s)^2 := by simp [nsmul_eq_mul]
      _ = _ := by rw [← hs2]; field_simp
  rw [e1,e2] at h
  apply h.trans_eq
  change _ = 2 * (V + ρ*L^2*γ^2)/(γ*s)
  have er : 2*ρ-ρ=ρ := by ring
  rw [er]
  field_simp

open MeasureTheory

-- The two estimates for a fixed envelope scale in Theorem 3.1.
def mEstimates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (C : Set E) (f : E → ℝ)
    (ρ q L : ℝ) (x0 : E) (a : ℕ → ℝ) (T : ℕ) (ν : ℕ → Measure E) : Prop :=
  let M := mEnv C f q
  let H := fun x => ‖gradient M x‖^2
  (∀ t, (∫ x, M x ∂ν (t+1)) ≤ (∫ x, M x ∂ν t) -
    a t * (q-ρ)/q * (∫ x, H x ∂ν t) + q*(a t)^2*L^2/2) ∧
  (BddBelow (f '' C) →
    (∫ z, H z.2 ∂mPick ν a T) ≤ q/(q-ρ) *
      ((M x0 - sInf (f '' C) + (q*L^2/2)*mSum (fun t => (a t)^2) T)/mSum a T))

-- [REPAIR] Algorithm 3.1's index law requires positive total weight. Zero
-- individual steps are harmless. The scale 1/(2ρ) requires ρ > 0.
-- [REPAIR] Use the finite infimum for the optimal value in the last two
-- bounds. It agrees with the printed minimum whenever that is attained.
-- [REPAIR] The mean in (A2) is Bochner integrable throughout U. The
-- bounded second moment in (A3) is imposed only at points of C.
-- [REPAIR] Lines 776–777 allow any real ρ. The two general estimates retain
-- q > ρ and use q > 0 exactly because 1/q is an envelope parameter (L909).
-- The inputs in line 977 give a step sequence for all natural times.
-- Each law at time t uses only the first t fresh samples.
-- Lemma 2.1, lines 886–889, identifies the oracle subgradient by its
-- quadratic support on the whole Euclidean space.
def claim_1 : Prop :=
  ∀ (E Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C U : Set E) (f : E → ℝ)
    (G : U → Ω → E) (x0 : E) (ρ L : ℝ) (a : ℕ → ℝ) (T : ℕ)
    (hx : x0 ∈ C) (hc : IsClosed C) (hv : Convex ℝ C),
    IsOpen U → C ⊆ U → 0 ≤ L → mWeak f ρ →
    Measurable (fun z : U × Ω => G z.1 z.2) →
    (∀ x : U, Integrable (G x) μ ∧ ∀ y : E,
      f x + inner ℝ (∫ ξ, G x ξ ∂μ) (y-(x:E)) - ρ/2*‖y-(x:E)‖^2 ≤ f y) →
    (∀ x : U, (x:E) ∈ C → MemLp (G x) 2 μ ∧ (∫ ξ, ‖G x ξ‖^2 ∂μ) ≤ L^2) →
    (∀ t, 0 ≤ a t) → 0 < mSum a T →
    let P := mProject (⟨x0,hx⟩ : C.Nonempty) hc hv
    let ν := mLaw μ P (mExt U G) a x0
    (∀ q : ℝ, 0 < q → ρ < q → mEstimates C f ρ q L x0 a T ν) ∧
    (∀ γ : ℝ, 0 < ρ → 0 < γ → (∀ t ≤ T, a t = γ/Real.sqrt ((T:ℝ)+1)) →
      BddBelow (f '' C) →
      (∫ z, ‖gradient (mEnv C f (2*ρ)) z.2‖^2 ∂mPick ν a T) ≤
        2*(mEnv C f (2*ρ) x0 - sInf (f '' C) + ρ*L^2*γ^2)/(γ*Real.sqrt ((T:ℝ)+1)))

theorem prove_claim_1 : claim_1 := by
  intro E Ω iE iI iF mE bE mΩ μ iμ C U f G x0 ρ L a T hx hc hv
    hU hCU _hL hw hG hsub hmoment ha hs
  let P := mProject (⟨x0,hx⟩ : C.Nonempty) hc hv
  let G' := mExt U G
  let ν := mLaw μ P G' a x0
  have hp : mProjection C P := m_project_spec ⟨x0,hx⟩ hc hv
  have hP := m_project_lip hv hp
  have hm : Measurable (fun z : E × Ω => G' z.1 z.2) := m_ext_meas hU.measurableSet hG
  have hg (x : E) (h : x ∈ C) : MemLp (G' x) 2 μ ∧ (∫ ξ, ‖G' x ξ‖^2 ∂μ) ≤ L^2 := by
    dsimp only [G']
    rw [m_ext_at G (hCU h)]
    exact hmoment ⟨x,hCU h⟩ h
  have hreg (t : ℕ) : mRegular C (ν t) := m_regular hx hc.measurableSet hP
    (fun x => (hp x).1) hm (fun x h => ⟨(hg x h).1.norm.integrable_sq,(hg x h).2⟩) t
  have main (q : ℝ) (hq0 : 0 < q) (hq : ρ < q) : mEstimates C f ρ q L x0 a T ν := by
    -- No sign condition on ρ enters this proof.
    have hGrow : mGrowth C f q ρ := mPoint_growth ⟨x0,hx⟩ hc hv hw hq
    let M := mEnv C f q
    let H := fun x => ‖gradient M x‖^2
    have hM : Continuous M := continuous_iff_continuousAt.mpr
      (fun x => (m_hasGradientAt hq0 hq hGrow x).continuousAt)
    have hMg := m_env_quadratic hq0 hq hGrow
    obtain ⟨K,hK⟩ := m_grad_lipschitz hq0 hq hGrow
    have hH : Continuous H := hK.continuous.norm.pow 2
    have hHg := m_lip_quadratic hK
    have hiH (t : ℕ) : Integrable H (ν t) := by
      let _ := (hreg t).1
      exact m_int_growth (hreg t).2.2 hH.measurable hHg
    have hstep (t : ℕ) : (∫ x, M x ∂ν (t+1)) ≤ (∫ x, M x ∂ν t) -
      a t*(q-ρ)/q*(∫ x, H x ∂ν t) + q*(a t)^2*L^2/2 := by
      apply m_lift t hP.continuous.measurable hm (hreg t) (hreg (t+1))
        hM.measurable hMg hH.measurable hHg
      intro x h
      apply m_one_step h (ha t) hq0 hq hP (fun z hz => m_project_fix hp hz)
        hGrow (m_gradient hq0 hq hGrow x) (hg x h).1 (hg x h).2
      · intro y _hy
        dsimp only [G']
        rw [m_ext_at G (hCU h)]
        exact (hsub ⟨x,hCU h⟩).2 y
      · obtain ⟨A,B,hb⟩ := hMg
        exact m_step_integrable hM hb hP (hg x h).1 x (a t)
    refine ⟨hstep, ?_⟩
    intro hb
    let _ := (hreg (T+1)).1
    have hMi := m_int_growth (hreg (T+1)).2.2 hM.measurable hMg
    have hlo : sInf (f '' C) ≤ ∫ x, M x ∂ν (T+1) := by
      calc
        _ = ∫ _x : E, sInf (f '' C) ∂ν (T+1) := by simp
        _ ≤ _ := integral_mono (integrable_const _) hMi (fun x =>
          (csInf_le hb ⟨mPoint C f q x, (hGrow x).1, rfl⟩).trans
            (le_add_of_nonneg_right (mul_nonneg (by linarith only [hq0]) (sq_nonneg _))))
    have hzero : (∫ x, M x ∂ν 0) = M x0 := by
      change (∫ x, M x ∂Measure.dirac x0) = M x0
      exact integral_dirac _ _
    change (∫ z, H z.2 ∂mPick ν a T) ≤ _
    rw [m_pick_expect ν a T hH.measurable hiH ha hs]
    have hh := m_telescope (A := fun t => ∫ x, M x ∂ν t)
      (H := fun t => ∫ x, H x ∂ν t) T hq0 hq hs hlo hstep
    change mSum (fun t => a t * ∫ x, H x ∂ν t) T / mSum a T ≤
      q/(q-ρ)*(((∫ x, M x ∂ν 0) - sInf (f '' C) +
        q*L^2/2*mSum (fun t => (a t)^2) T)/mSum a T) at hh
    rw [hzero] at hh
    exact hh
  refine ⟨main, ?_⟩
  intro γ hr hγ hac hb
  exact m_const_rate T hγ hr hac ((main (2*ρ) (by positivity) (by linarith)).2 hb)

end Audit.A11404
