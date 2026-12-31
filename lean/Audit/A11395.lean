import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Metrizable.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11395

open MeasureTheory

def sgdSubgrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Set E) (F : E → ℝ) (x g : E) : Prop :=
  ∀ y ∈ W, F x + inner ℝ g (y - x) ≤ F y

def sgdStrong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Set E) (F : E → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ W, ∀ g, sgdSubgrad W F x g → ∀ y ∈ W,
    F x + inner ℝ g (y - x) + L / 2 * ‖y - x‖^2 ≤ F y

noncomputable def sgdProject {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {W : Set E} (h0 : (0 : E) ∈ W) (hc : IsClosed W)
    (hv : Convex ℝ W) (u : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex ⟨0, h0⟩ hc.isComplete hv u)

def sgdProjection {E : Type*} [NormedAddCommGroup E] (W : Set E) (P : E → E) : Prop :=
  ∀ u, P u ∈ W ∧ ‖u - P u‖ = ⨅ v : W, ‖u - (v : E)‖

theorem sgd_project_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {W : Set E} (h0 : (0 : E) ∈ W) (hc : IsClosed W)
    (hv : Convex ℝ W) : sgdProjection W (sgdProject h0 hc hv) :=
  fun u => Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex ⟨0, h0⟩ hc.isComplete hv u)

theorem sgd_project_cont {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} {P : E → E} (hv : Convex ℝ W) (hp : sgdProjection W P) : Continuous P := by
  suffices LipschitzWith 1 P from this.continuous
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

-- No measurability of F outside the query points is needed. Where F admits
-- a subgradient its strict superlevel sets agree with unions of open halfspaces.
theorem sgd_meas_value {Ω : Type*} {E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} {W : Set E} {F : E → ℝ} {x v : Ω → E}
    (hx : AEStronglyMeasurable x μ) (hw : ∀ᵐ ω ∂μ, x ω ∈ W)
    (hsub : ∀ᵐ ω ∂μ, sgdSubgrad W F (x ω) (v ω)) :
    AEStronglyMeasurable (fun ω => F (x ω)) μ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply AEMeasurable.aestronglyMeasurable
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro c
  let U : Set E := {z | ∃ y ∈ W, ∃ p, sgdSubgrad W F y p ∧ c < F y + inner ℝ p (z - y)}
  have ho : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨y, hy, p, hp, hz⟩
    refine ⟨{q | c < F y + inner ℝ p (q - y)}, ?_, ?_, hz⟩
    · exact fun _ hq => ⟨y, hy, p, hp, hq⟩
    · exact isOpen_lt continuous_const
        (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))
  refine (hx.aemeasurable.nullMeasurable ho.measurableSet).congr ?_
  filter_upwards [hw, hsub] with ω hω hs
  change x ω ∈ U ↔ c < F (x ω)
  constructor
  · rintro ⟨y, _, p, hp, h⟩
    exact h.trans_le (hp _ hω)
  · intro h
    exact ⟨x ω, hω, v ω, hs, by simpa using h⟩

theorem sgd_support_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} {F : E → ℝ} {L : ℝ} (hstrong : sgdStrong W F L)
    {x y g : E} (hx : x ∈ W) (hy : y ∈ W) (hg : sgdSubgrad W F x g) :
    F x - F y + L / 2 * ‖x - y‖^2 ≤ inner ℝ g (x - y) := by
  have h := hstrong x hx g hg y hy
  rw [norm_sub_rev y x, ← neg_sub x y, inner_neg_right] at h
  linarith only [h]

abbrev sgdQuery {Ω E : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (x : Ω → E) : MeasurableSpace Ω := by
  letI : MeasurableSpace E := borel E
  exact {
    MeasurableSet' := fun A => MeasurableSet A ∧ ∃ B : Set E, MeasurableSet B ∧ A =ᵐ[μ] x ⁻¹' B
    measurableSet_empty := ⟨MeasurableSet.empty, ∅, MeasurableSet.empty, by
      rw [Set.preimage_empty]⟩
    measurableSet_compl := by
      rintro A ⟨hA, B, hB, he⟩
      exact ⟨hA.compl, Bᶜ, hB.compl, Filter.EventuallyEqSet.compl he⟩
    measurableSet_iUnion := by
      intro A hA
      choose B hB he using fun i => (hA i).2
      refine ⟨MeasurableSet.iUnion fun i => (hA i).1, ⋃ i, B i, MeasurableSet.iUnion hB, ?_⟩
      rw [Set.preimage_iUnion]
      exact Filter.EventuallyEqSet.countable_iUnion he
  }

theorem sgdQuery_le {Ω E : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (x : Ω → E) : sgdQuery μ x ≤ m₀ :=
  fun _ h => h.1

theorem sgdQuery_meas {Ω E : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {x : Ω → E} (hx : AEStronglyMeasurable x μ) :
    AEStronglyMeasurable[sgdQuery μ x] x μ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  refine ⟨hx.mk x, stronglyMeasurable_iff_measurable_separable.mpr
    ⟨?_, hx.stronglyMeasurable_mk.isSeparable_range⟩, hx.ae_eq_mk⟩
  intro B hB
  exact ⟨hx.stronglyMeasurable_mk.measurable hB, B, hB, hx.ae_eq_mk.symm.preimage B⟩

theorem sgdQuery_congr {Ω E : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {x y : Ω → E} (h : x =ᵐ[μ] y) : sgdQuery μ x = sgdQuery μ y := by
  apply MeasurableSpace.ext
  intro A
  constructor
  · rintro ⟨hA, B, hB, he⟩
    exact ⟨hA, B, hB, he.trans (h.preimage B)⟩
  · rintro ⟨hA, B, hB, he⟩
    exact ⟨hA, B, hB, he.trans (h.symm.preimage B)⟩

theorem sgdQuery_version {Ω E : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x y g : Ω → E} (h : x =ᵐ[μ] y) (hy : StronglyMeasurable y) (hg : Integrable g μ) :
    μ[g | (borel E).comap y] =ᵐ[μ] μ[g | sgdQuery μ x] := by
  rw [sgdQuery_congr h]
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hym : (borel E).comap y ≤ m₀ := hy.measurable.comap_le
  have hsub : (borel E).comap y ≤ sgdQuery μ y := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨hy.measurable hB, B, hB, Filter.EventuallyEqSet.rfl⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (sgdQuery_le μ y) hg
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono hsub).aestronglyMeasurable
  rintro A ⟨_, B, hB, he⟩ _
  have hpre : MeasurableSet[(borel E).comap y] (y ⁻¹' B) := ⟨B, hB, rfl⟩
  rw [setIntegral_congr_set (f := μ[g | (borel E).comap y]) he,
    setIntegral_condExp hym hg hpre, setIntegral_congr_set (f := g) he]

theorem sgd_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : Convex ℝ W) {u z y : E} (hz : z ∈ W)
    (hproj : ‖u - z‖ = ⨅ v : W, ‖u - (v : E)‖) (hy : y ∈ W) :
    ‖z - y‖ ≤ ‖u - y‖ := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hW hz).mp hproj y hy
  have heq : u - z - (y - z) = u - y := sub_sub_sub_cancel_right _ _ _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_rev z y, ← heq, norm_sub_sq_real (u - z)]
  linarith only [h, sq_nonneg ‖u - z‖]

theorem sgd_geom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : Convex ℝ W) {x z y g : E} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ W)
    (hproj : ‖(x - (1 / r) • g) - z‖ = ⨅ v : W, ‖(x - (1 / r) • g) - (v : E)‖)
    (hy : y ∈ W) :
    2 * inner ℝ g (x - y) ≤ r * ‖x - y‖^2 - r * ‖z - y‖^2 + (1 / r) * ‖g‖^2 := by
  have hp := pow_le_pow_left₀ (norm_nonneg _) (sgd_proj hW hz hproj hy) 2
  have hs : r * ‖z - y‖^2 ≤ r * ‖x - y‖^2 - 2 * inner ℝ g (x - y) + (1 / r) * ‖g‖^2 := by
    refine (mul_le_mul_of_nonneg_left hp hr.le).trans_eq ?_
    rw [sub_right_comm x ((1 / r) • g) y, norm_sub_sq_real (x - y),
      real_inner_smul_right, real_inner_comm g, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hr)]
    field_simp
  linarith only [hs]

-- [REPAIR] At the given query in lines 230, 265 and 269, use the mean
-- given that query alone. The draws can be dependent. The query sigma
-- algebra consists of ambient events equal almost everywhere to a Borel
-- preimage under w t. No information from past draws is added.
-- [REPAIR] MemLp 2 records the finite Bochner second moment. The numerical
-- bound is unconditional as in lines 269 and 275.
-- [REPAIR] A run satisfying the hypotheses at all times satisfies them
-- through each finite T. Only those T draws are needed for the bound.
def sgdRun {Ω : Type*} {E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) (W : Set E) (F : E → ℝ) (P : E → E) (L G : ℝ)
    (T : ℕ) (w g : ℕ → Ω → E) : Prop :=
  (w 1 =ᵐ[μ] fun _ => 0) ∧
  ∀ t, 1 ≤ t → t ≤ T →
    MemLp (g t) 2 μ ∧ (∫ ω, ‖g t ω‖^2 ∂μ) ≤ G^2 ∧
    (∀ᵐ ω ∂μ, sgdSubgrad W F (w t ω) (μ[g t | sgdQuery μ (w t)] ω)) ∧
    (w (t + 1) =ᵐ[μ] fun ω => P (w t ω - (1 / (L * (t : ℝ))) • g t ω))

-- Theorem 1, strongly convex objective, last pre-update iterate.
def claim_1 : Prop :=
  ∀ (Ω : Type*) (E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Set E) (F : E → ℝ) (xStar : E) (L G : ℝ) (T : ℕ)
    (w g : ℕ → Ω → E) (h0 : (0 : E) ∈ W) (hc : IsClosed W) (hv : ConvexOn ℝ W F),
    xStar ∈ W → (∀ y ∈ W, F xStar ≤ F y) →
    0 < L → sgdStrong W F L → 1 < T →
    sgdRun μ W F (sgdProject h0 hc hv.1) L G T w g →
    (∫ ω, F (w T ω) - F xStar ∂μ) ≤
      17 * G^2 * (1 + Real.log T) / (L * (T : ℝ))

theorem sgd_regular {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Set E} {F : E → ℝ} {P : E → E} {L G : ℝ} {T : ℕ}
    {w g : ℕ → Ω → E}
    (h0 : (0 : E) ∈ W) (hv : Convex ℝ W) (hp : sgdProjection W P)
    (hs : sgdRun μ W F P L G T w g) (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ T + 1) :
    (∀ᵐ ω ∂μ, w t ω ∈ W) ∧ MemLp (w t) 2 μ := by
  obtain ⟨hw, hd⟩ := hs
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨?_, (memLp_const (0 : E)).ae_eq hw.symm⟩
    filter_upwards [hw] with ω hω
    rw [hω]
    exact h0
  | succ t ht ih =>
    obtain ⟨_, hl⟩ := ih (by omega)
    obtain ⟨hg, _, _, heq⟩ := hd t ht (by omega)
    let u := w t - (1 / (L * (t : ℝ))) • g t
    have hlu : MemLp u 2 μ := hl.sub (hg.const_smul _)
    have hw' : AEStronglyMeasurable (w (t + 1)) μ :=
      ((sgd_project_cont hv hp).comp_aestronglyMeasurable hlu.aestronglyMeasurable).congr heq.symm
    refine ⟨?_, hlu.of_le hw' ?_⟩
    · filter_upwards [heq] with ω hω
      rw [hω]
      exact (hp _).1
    · filter_upwards [heq] with ω hω
      rw [hω]
      change ‖P (u ω)‖ ≤ ‖u ω‖
      simpa only [sub_zero] using sgd_proj hv (hp (u ω)).1 (hp (u ω)).2 h0

theorem sgd_int_inner {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {g d : Ω → E}
    (hg : MemLp g 2 μ) (hd : MemLp d 2 μ) :
    Integrable (fun ω => inner ℝ (g ω) (d ω)) μ := by
  refine (hg.norm.integrable_sq.add hd.norm.integrable_sq).mono'
    (hg.aestronglyMeasurable.inner hd.aestronglyMeasurable) ?_
  filter_upwards with ω
  change ‖inner ℝ (g ω) (d ω)‖ ≤ ‖g ω‖ ^ 2 + ‖d ω‖ ^ 2
  exact (norm_inner_le_norm _ _).trans
    ((le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) one_le_two).trans
      (by rw [← mul_assoc]; exact two_mul_le_add_sq _ _))

theorem sgdConditional {Ω E : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {d e g : Ω → E} {A V : Ω → ℝ} {r L k b : ℝ}
    (hd : MemLp d 2 μ) (_he : MemLp e 2 μ) (hg : MemLp g 2 μ)
    (had : AEStronglyMeasurable[m] d μ) (hA : Integrable A μ) (hV : Integrable V μ)
    (hproj : ∀ᵐ ω ∂μ, 2 * inner ℝ (g ω) (d ω) ≤
      r * ‖d ω‖^2 - r * ‖e ω‖^2 + (1 / r) * ‖g ω‖^2)
    (hsub : ∀ᵐ ω ∂μ, A ω - b + L / 2 * ‖d ω‖^2 ≤ inner ℝ (μ[g | m] ω) (d ω))
    (hb : ∀ᵐ ω ∂μ, V ω ≤ k * b + r / 2 * ‖e ω‖^2) :
    ∀ᵐ ω ∂μ, μ[fun z => A z - (1 / r) * ‖g z‖^2 / 2 + V z | m] ω ≤
      (k + 1) * b + (r - L) / 2 * ‖d ω‖^2 := by
  let : MeasurableSpace Ω := m₀
  let J := fun ω => inner ℝ (g ω) (d ω)
  let X := fun ω => A ω - (1 / r) * ‖g ω‖^2 / 2 + V ω
  let R := fun ω => (k + 1) * b + (r - L) / 2 * ‖d ω‖^2
  have hJ : Integrable J μ := sgd_int_inner hg hd
  have hX : Integrable X μ :=
    (hA.sub ((hg.norm.integrable_sq.const_mul (1 / r)).div_const 2)).add hV
  have hR : Integrable R μ :=
    (integrable_const ((k + 1) * b)).add (hd.norm.integrable_sq.const_mul ((r - L) / 2))
  have hc : Continuous (fun x : E => (k + 1) * b + (r - L) / 2 * ‖x‖^2) :=
    continuous_const.add (continuous_const.mul (continuous_norm.pow 2))
  have hRm : AEStronglyMeasurable[m] R μ := hc.comp_aestronglyMeasurable had
  have hpull : μ[J | m] =ᵐ[μ] fun ω => inner ℝ (μ[g | m] ω) (d ω) :=
    condExp_bilin_of_aestronglyMeasurable_right (innerSL ℝ (E := E)) had hJ
      (hg.integrable one_le_two)
  have hle : X + J ≤ᵐ[μ] R + μ[J | m] := by
    filter_upwards [hproj, hsub, hb, hpull] with ω hp hs hv hj
    change X ω + J ω ≤ R ω + μ[J | m] ω
    rw [hj]
    dsimp only [X, J, R]
    linarith only [hp, hs, hv]
  have hi : Integrable (R + μ[J | m]) μ := hR.add integrable_condExp
  have hmeas : AEStronglyMeasurable[m] (R + μ[J | m]) μ :=
    hRm.add stronglyMeasurable_condExp.aestronglyMeasurable
  have hfix := condExp_of_aestronglyMeasurable' hm hmeas hi
  have hmono := condExp_mono (m := m) (hX.add hJ) hi hle
  have hsum := (condExp_add hX hJ m).symm.trans_le (hmono.trans_eq hfix)
  filter_upwards [hsum] with ω hω
  change μ[X | m] ω + μ[J | m] ω ≤ R ω + μ[J | m] ω at hω
  exact le_of_add_le_add_right hω

theorem sgd_integrable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Set E} {F : E → ℝ} {xStar : E} {x v : Ω → E}
    (hs : xStar ∈ W) (hmin : ∀ y ∈ W, F xStar ≤ F y)
    (hx : MemLp x 2 μ) (hv : MemLp v 2 μ) (hw : ∀ᵐ ω ∂μ, x ω ∈ W)
    (hsub : ∀ᵐ ω ∂μ, sgdSubgrad W F (x ω) (v ω)) :
    Integrable (fun ω => F (x ω)) μ := by
  have hm := sgd_meas_value hx.aestronglyMeasurable hw hsub
  have hi := sgd_int_inner hv (hx.sub (memLp_const xStar))
  have hgap : Integrable (fun ω => F (x ω) - F xStar) μ := by
    refine hi.mono' (hm.sub aestronglyMeasurable_const) ?_
    filter_upwards [hw, hsub] with ω hω h
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin _ hω))]
    change F (x ω) - F xStar ≤ inner ℝ (v ω) (x ω - xStar)
    have hb := h xStar hs
    rw [← neg_sub (x ω) xStar, inner_neg_right] at hb
    linarith only [hb]
  have htotal : Integrable (fun ω => (F (x ω) - F xStar) + F xStar) μ :=
    hgap.add (integrable_const (F xStar))
  simpa only [sub_add_cancel] using htotal

noncomputable def sgdCost {Ω E : Type*} [NormedAddCommGroup E]
    (F : E → ℝ) (w g : ℕ → Ω → E) (L : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  F (w t ω) - (1 / (L * (t : ℝ))) * ‖g t ω‖^2 / 2

theorem sgd_cost_integrable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {F : E → ℝ} {w g : ℕ → Ω → E} {L : ℝ} {t : ℕ}
    (hf : Integrable (fun ω => F (w t ω)) μ) (hg : MemLp (g t) 2 μ) :
    Integrable (sgdCost F w g L t) μ :=
  hf.sub' ((hg.norm.integrable_sq.const_mul (1 / (L * (t : ℝ)))).div_const 2)

theorem sgd_cost_lower {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {F : E → ℝ} {w g : ℕ → Ω → E} {L G : ℝ} {t : ℕ}
    (hL : 0 < L) (hf : Integrable (fun ω => F (w t ω)) μ) (hg : MemLp (g t) 2 μ)
    (hmom : (∫ ω, ‖g t ω‖^2 ∂μ) ≤ G^2) :
    (∫ ω, F (w t ω) ∂μ) - (G^2 / (2 * L)) / (t : ℝ) ≤ ∫ ω, sgdCost F w g L t ω ∂μ := by
  unfold sgdCost
  have hi := (hg.norm.integrable_sq.const_mul (1 / (L * (t : ℝ)))).div_const 2
  rw [integral_sub hf hi, integral_div, integral_const_mul]
  apply sub_le_sub_left
  calc
    _ ≤ 1 / (L * (t : ℝ)) * G^2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmom (by positivity)) (by positivity)
    _ = _ := by ring

theorem sgd_cost_sum (f c : ℕ → ℝ) (C b : ℝ) (a T : ℕ) (ha : 1 ≤ a) (haT : a ≤ T)
    (hl : ∀ t, 1 ≤ t → t ≤ T → f t - C / (t : ℝ) ≤ c t)
    (hu : (∑ t ∈ Finset.Icc a T, c t) ≤ (((T - a : ℕ) : ℝ) + 1) * b) :
    (∑ t ∈ Finset.Icc a T, (f t - b)) ≤ ∑ t ∈ Finset.Icc a T, C / (t : ℝ) := by
  have h := (Finset.sum_le_sum (s := Finset.Icc a T)
    (f := fun t => f t - C / (t : ℝ)) (g := c)
    (fun t ht => hl t (ha.trans (Finset.mem_Icc.mp ht).1) (Finset.mem_Icc.mp ht).2)).trans hu
  rw [Finset.sum_sub_distrib] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    show T + 1 - a = T - a + 1 by omega, Nat.cast_add_one]
  linarith only [h]

theorem sgdBack {Ω E : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Set E) (F : E → ℝ) (w : ℕ → Ω → E)
    (C : ℕ → Ω → ℝ) (m : ℕ → MeasurableSpace Ω) (L : ℝ) (hL : 0 < L) (T : ℕ)
    (hm : ∀ t, m t ≤ m₀) (hc : ∀ t, 1 ≤ t → t ≤ T → Integrable (C t) μ)
    (hstep : ∀ t, 1 ≤ t → t ≤ T → ∀ V : Ω → ℝ, Integrable V μ → ∀ y ∈ W,
      (∀ᵐ ω ∂μ, V ω ≤ ((T - t : ℕ) : ℝ) * F y +
        L * (t : ℝ) / 2 * ‖w (t+1) ω - y‖^2) →
      ∀ᵐ ω ∂μ, μ[fun z => C t z + V z | m t] ω ≤
        (((T - t : ℕ) : ℝ) + 1) * F y + (L * (t : ℝ) - L) / 2 * ‖w t ω - y‖^2)
    (a : ℕ) (ha : 1 ≤ a) (haT : a ≤ T) :
    ∃ U : Ω → ℝ, Integrable U μ ∧
      (∫ ω, U ω ∂μ) = (∑ t ∈ Finset.Icc a T, ∫ ω, C t ω ∂μ) ∧
      ∀ y ∈ W, ∀ᵐ ω ∂μ, U ω ≤ (((T - a : ℕ) : ℝ) + 1) * F y +
        (L * (a : ℝ) - L) / 2 * ‖w a ω - y‖^2 := by
  have back : ∀ b : ℕ, b ≤ T + 1 → 1 ≤ b →
      ∃ V : Ω → ℝ, Integrable V μ ∧
        (∫ ω, V ω ∂μ) = (∑ t ∈ Finset.Icc b T, ∫ ω, C t ω ∂μ) ∧
        ∀ y ∈ W, ∀ᵐ ω ∂μ, V ω ≤ ((T + 1 - b : ℕ) : ℝ) * F y +
          (L * (b : ℝ) - L) / 2 * ‖w b ω - y‖^2 := by
    intro b hb
    induction hb using Nat.decreasingInduction with
    | self =>
      intro _
      refine ⟨fun _ => 0, integrable_const _, ?_, ?_⟩
      · simp
      · intro y _
        apply Filter.Eventually.of_forall
        intro ω
        rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, Nat.cast_add_one,
          show L * ((T : ℝ) + 1) - L = L * T by ring]
        positivity
    | of_succ t ht ih =>
      intro ht1
      have htT : t ≤ T := by omega
      obtain ⟨V, hV, hVI, hbound⟩ := ih (by omega)
      refine ⟨μ[fun z => C t z + V z | m t], integrable_condExp, ?_, ?_⟩
      · have hset : Finset.Icc t T = insert t (Finset.Icc (t + 1) T) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [integral_condExp (hm t), integral_add (hc t ht1 htT) hV, hVI, hset,
          Finset.sum_insert (by simp)]
      · intro y hy
        rw [show T + 1 - t = T - t + 1 by omega, Nat.cast_add_one]
        apply hstep t ht1 htT V hV y hy
        have hv := hbound y hy
        rw [show T + 1 - (t + 1) = T - t by omega, Nat.cast_add_one,
          show L * ((t : ℝ) + 1) - L = L * t by ring] at hv
        exact hv
  have result := back a (by omega) ha
  rw [show T + 1 - a = T - a + 1 by omega, Nat.cast_add_one] at result
  exact result

theorem sgdLift {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {W : Set E} {F : E → ℝ} {x : Ω → E} {V : Ω → ℝ} {k r : ℝ}
    (hx : AEStronglyMeasurable x μ) (hF : AEStronglyMeasurable (fun ω => F (x ω)) μ)
    (hw : ∀ᵐ ω ∂μ, x ω ∈ W)
    (hb : ∀ y ∈ W, ∀ᵐ ω ∂μ, V ω ≤ k * F y + r * ‖x ω - y‖^2) :
    ∀ᵐ ω ∂μ, V ω ≤ k * F (x ω) := by
  obtain ⟨s, hs, hsx⟩ := (hx.prodMk hF).isSeparable_ae_range
  let t := {p : E × ℝ | p ∈ s ∧ p.1 ∈ W ∧ p.2 = F p.1}
  have hts : t ⊆ s := fun _ hp => hp.1
  obtain ⟨d, hd, hcount, hdense⟩ := (hs.mono hts).exists_countable_dense_subset
  have hall : ∀ᵐ ω ∂μ, ∀ p ∈ d, V ω ≤ k * p.2 + r * ‖x ω - p.1‖^2 := by
    apply (ae_ball_iff hcount).mpr
    intro p hp
    obtain ⟨_, hpw, hpf⟩ := hd hp
    rw [hpf]
    exact hb p.1 hpw
  filter_upwards [hsx, hw, hall] with ω hsω hwω hallω
  have hcont : Continuous (fun p : E × ℝ => k * p.2 + r * ‖x ω - p.1‖^2) := by
    fun_prop
  have hclosed : IsClosed {p : E × ℝ | V ω ≤ k * p.2 + r * ‖x ω - p.1‖^2} :=
    isClosed_le continuous_const hcont
  have hm : (x ω, F (x ω)) ∈ closure d := hdense ⟨hsω, hwω, rfl⟩
  have hlast : V ω ≤ k * F (x ω) + r * ‖x ω - x ω‖^2 :=
    closure_minimal (fun p hp => hallω p hp) hclosed hm
  simpa using hlast

-- The scalar continuation is constructed by backward induction. At each
-- round the comparator y is deterministic and the conditioning is on w t.
theorem sgd_continuation {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Set E} {F : E → ℝ} {P : E → E} {L G : ℝ} {T : ℕ} {w g : ℕ → Ω → E}
    (hv : Convex ℝ W) (hp : sgdProjection W P) (hs : sgdRun μ W F P L G T w g)
    (hL : 0 < L) (hstrong : sgdStrong W F L)
    (hreg : ∀ t, 1 ≤ t → t ≤ T + 1 → (∀ᵐ ω ∂μ, w t ω ∈ W) ∧ MemLp (w t) 2 μ)
    (hval : ∀ t, 1 ≤ t → t ≤ T → Integrable (fun ω => F (w t ω)) μ)
    (a : ℕ) (ha : 1 ≤ a) (haT : a ≤ T) :
    ∃ U : Ω → ℝ, Integrable U μ ∧
      (∫ ω, U ω ∂μ) = (∑ t ∈ Finset.Icc a T, ∫ ω, sgdCost F w g L t ω ∂μ) ∧
      ∀ y ∈ W, ∀ᵐ ω ∂μ, U ω ≤ (((T - a : ℕ) : ℝ) + 1) * F y +
        (L * (a : ℝ) - L) / 2 * ‖w a ω - y‖^2 := by
  refine sgdBack W F w (sgdCost F w g L) (fun t => sgdQuery μ (w t)) L hL T
    (fun t => sgdQuery_le μ (w t)) ?_ ?_ a ha haT
  · intro t ht htT
    exact sgd_cost_integrable (hval t ht htT) (hs.2 t ht htT).1
  · intro t ht htT V hV y hy hbound
    have htr : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    have hr : 0 < L * (t : ℝ) := mul_pos hL htr
    obtain ⟨hw, hl⟩ := hreg t ht (by omega)
    have hl' := (hreg (t + 1) (by omega) (by omega)).2
    obtain ⟨hg, _, hsub, heq⟩ := hs.2 t ht htT
    have hmeas := sgdQuery_meas hl.aestronglyMeasurable
    refine sgdConditional (sgdQuery_le μ (w t))
      (d := fun z => w t z - y) (e := fun z => w (t + 1) z - y)
      (r := L * (t : ℝ)) (L := L) (k := ((T - t : ℕ) : ℝ)) (b := F y)
      (hl.sub (memLp_const y)) (hl'.sub (memLp_const y)) hg
      (hmeas.sub aestronglyMeasurable_const) (hval t ht htT) hV ?_ ?_ hbound
    · filter_upwards [heq] with ω hω
      rw [hω]
      exact sgd_geom hv hr (hp _).1 (hp _).2 hy
    · filter_upwards [hw, hsub] with ω hx hsω
      exact sgd_support_bound hstrong hx hy hsω

-- The first interval starts at 1. Other intervals use their own initial
-- iterate as comparator only after the backward inequalities are proved.
theorem sgd_compare {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Set E} {F : E → ℝ} {P : E → E} {L G : ℝ} {T : ℕ} {w g : ℕ → Ω → E}
    (hv : Convex ℝ W) (hp : sgdProjection W P) (hs : sgdRun μ W F P L G T w g)
    (hL : 0 < L) (hstrong : sgdStrong W F L)
    (hreg : ∀ t, 1 ≤ t → t ≤ T + 1 → (∀ᵐ ω ∂μ, w t ω ∈ W) ∧ MemLp (w t) 2 μ)
    (hval : ∀ t, 1 ≤ t → t ≤ T → Integrable (fun ω => F (w t ω)) μ)
    (a : ℕ) (ha : 1 ≤ a) (haT : a ≤ T) (b : ℝ)
    (hchoice : (a = 1 ∧ ∃ y ∈ W, b = F y) ∨ b = ∫ ω, F (w a ω) ∂μ) :
    (∑ t ∈ Finset.Icc a T, ((∫ ω, F (w t ω) ∂μ) - b)) ≤
      ∑ t ∈ Finset.Icc a T, (G^2 / (2 * L)) / (t : ℝ) := by
  obtain ⟨U, hi, he, hb⟩ :=
    sgd_continuation hv hp hs hL hstrong hreg hval a ha haT
  refine sgd_cost_sum (fun t => ∫ ω, F (w t ω) ∂μ)
    (fun t => ∫ ω, sgdCost F w g L t ω ∂μ) _ b a T ha haT ?_ ?_
  · intro t ht htT
    obtain ⟨hg, hmom, _, _⟩ := hs.2 t ht htT
    exact sgd_cost_lower hL (hval t ht htT) hg hmom
  · rw [← he]
    rcases hchoice with ⟨rfl, y, hy, rfl⟩ | rfl
    · have hU : ∀ᵐ ω ∂μ, U ω ≤ (((T - 1 : ℕ) : ℝ) + 1) * F y := by
        simpa only [Nat.cast_one, mul_one, sub_self, zero_div, zero_mul, add_zero] using hb y hy
      have h := integral_mono_ae hi (integrable_const ((((T - 1 : ℕ) : ℝ) + 1) * F y)) hU
      simpa using h
    · obtain ⟨hw, hl⟩ := hreg a ha (by omega)
      have hF := hval a ha haT
      have hU := sgdLift hl.aestronglyMeasurable hF.aestronglyMeasurable hw hb
      have h := integral_mono_ae hi (hF.const_mul (((T - a : ℕ) : ℝ) + 1)) hU
      rw [integral_const_mul] at h
      exact h

theorem sgd_suffix_step (s x k d : ℝ) (hk : 0 < k)
    (h : x + s - (k + 1) * x ≤ (k + 1) * d) :
    s / k ≤ (x + s) / (k + 1) + d / k := by
  rw [← sub_le_iff_le_add, ← sub_div, div_le_div_iff₀ hk (by positivity)]
  linarith only [h]

theorem sgd_suffix_iter (f : ℕ → ℝ) (T : ℕ) (d : ℝ)
    (hs : ∀ a, 1 ≤ a → a ≤ T → T ≤ 2 * a →
       (∑ t ∈ Finset.Icc a T, (f t - f a)) ≤ ∑ _t ∈ Finset.Icc a T, d)
    (k : ℕ) (hk : k ≤ T / 2) :
    f T ≤ (∑ t ∈ Finset.Icc (T - k) T, f t) / ((k : ℝ) + 1) +
      d * (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    let a := T - (k + 1)
    have hset : Finset.Icc a T = insert a (Finset.Icc (T - k) T) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hout : a ∉ Finset.Icc (T - k) T := by
      rw [Finset.mem_Icc]
      omega
    have h := hs a (by omega) (by omega) (by omega)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, Nat.card_Icc, show T + 1 - a = k + 1 + 1 by omega,
      Nat.cast_add_one, Nat.cast_add_one, hset, Finset.sum_insert hout] at h
    have step := sgd_suffix_step _ _ _ _ (by positivity) h
    rw [hset, Finset.sum_insert hout, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_add_one, mul_add, ← div_eq_mul_inv]
    linarith only [prev, step]

theorem sgd_suffix (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (T : ℕ) (hT : 1 < T)
    (hf : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ f t)
    (hall : (∑ t ∈ Finset.Icc 1 T, f t) ≤ ∑ t ∈ Finset.Icc 1 T, C / (t : ℝ))
    (hsuf : ∀ a, 1 ≤ a → a ≤ T →
      (∑ t ∈ Finset.Icc a T, (f t - f a)) ≤ ∑ t ∈ Finset.Icc a T, C / (t : ℝ)) :
    f T ≤ 4 * C * (1 + Real.log T) / (T : ℝ) := by
  have hTp : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT.le)
  let d := C / ((T : ℝ) / 2)
  have hd : 0 ≤ d := by unfold d; positivity
  have hs : ∀ a, 1 ≤ a → a ≤ T → T ≤ 2 * a →
      (∑ t ∈ Finset.Icc a T, (f t - f a)) ≤ ∑ _t ∈ Finset.Icc a T, d := by
    intro a ha haT h2
    apply (hsuf a ha haT).trans
    apply Finset.sum_le_sum
    intro t ht
    have ht' := (Finset.mem_Icc.mp ht).1
    have h2t : (T : ℝ) ≤ 2 * t := by exact_mod_cast (show T ≤ 2 * t by omega)
    exact div_le_div₀ hC le_rfl (half_pos hTp) (by linarith only [h2t])
  have hsum : (∑ t ∈ Finset.Icc (T - T / 2) T, f t) ≤ C * (1 + Real.log T) := by
    calc
      _ ≤ ∑ t ∈ Finset.Icc 1 T, f t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
          fun t ht _ => hf t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
      _ ≤ ∑ t ∈ Finset.Icc 1 T, C / (t : ℝ) := hall
      _ = C * (harmonic T : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
          Finset.mul_sum, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T) hC
  have hden : (T : ℝ) ≤ 2 * (((T / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show T ≤ 2 * (T / 2 + 1) by omega)
  have hhar : (harmonic (T / 2) : ℝ) ≤ 1 + Real.log T := by
    apply (harmonic_le_one_add_log _).trans
    have hp : 0 < ((T / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < T / 2 by omega)
    exact add_le_add le_rfl (Real.log_le_log hp (by exact_mod_cast Nat.div_le_self T 2))
  apply (sgd_suffix_iter f T d hs (T / 2) le_rfl).trans
  calc
    _ ≤ C * (1 + Real.log T) / ((T : ℝ) / 2) + d * (1 + Real.log T) :=
      add_le_add (div_le_div₀ (by positivity) hsum (half_pos hTp) (by linarith only [hden]))
        (mul_le_mul_of_nonneg_left hhar hd)
    _ = _ := by unfold d; ring

theorem prove_claim_1 : claim_1 := by
  intro Ω E _ _ _ _ μ _ W F xStar L G T w g h0 hc hv hs hmin hL hstrong hT hrun
  have hp := sgd_project_spec h0 hc hv.1
  have hreg := sgd_regular h0 hv.1 hp hrun
  have hval (t : ℕ) (ht : 1 ≤ t) (htT : t ≤ T) :
      Integrable (fun ω => F (w t ω)) μ := by
    obtain ⟨hx, hl⟩ := hreg t ht (by omega)
    obtain ⟨hg, _, hsub, _⟩ := hrun.2 t ht htT
    exact sgd_integrable hs hmin hl (hg.condExp one_le_two) hx hsub
  let f (t : ℕ) := (∫ ω, F (w t ω) ∂μ) - F xStar
  let C := G^2 / (2 * L)
  have hC : 0 ≤ C := by unfold C; positivity
  have hconst : (∫ _ω : Ω, F xStar ∂μ) = F xStar := by simp
  have hf (t : ℕ) (ht : 1 ≤ t) (htT : t ≤ T) : 0 ≤ f t := by
    refine sub_nonneg.mpr (hconst.symm.trans_le ?_)
    refine integral_mono_ae (integrable_const _) (hval t ht htT) ?_
    filter_upwards [(hreg t ht (by omega)).1] with ω hw using hmin _ hw
  have hcomp := sgd_compare hv.1 hp hrun hL hstrong hreg hval
  have hall : (∑ t ∈ Finset.Icc 1 T, f t) ≤ ∑ t ∈ Finset.Icc 1 T, C / (t : ℝ) :=
    hcomp 1 le_rfl hT.le (F xStar) (Or.inl ⟨rfl, xStar, hs, rfl⟩)
  have hsuf (a : ℕ) (ha : 1 ≤ a) (haT : a ≤ T) :
      (∑ t ∈ Finset.Icc a T, (f t - f a)) ≤ ∑ t ∈ Finset.Icc a T, C / (t : ℝ) := by
    simp only [f, sub_sub_sub_cancel_right]
    exact hcomp a ha haT (∫ ω, F (w a ω) ∂μ) (Or.inr rfl)
  have hbound := sgd_suffix f C hC T hT hf hall hsuf
  rw [integral_sub (hval T hT.le le_rfl) (integrable_const (F xStar)), hconst]
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr (show 0 < T by omega)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT.le)
  calc
    _ ≤ 4 * C * (1 + Real.log T) / (T : ℝ) := hbound
    _ = 2 * G^2 * (1 + Real.log T) / (L * (T : ℝ)) := by
      unfold C
      ring
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
          (by positivity)) (by positivity)

end Audit.A11395
