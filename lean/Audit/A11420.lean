import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11420

open MeasureTheory Filter Topology
open scoped BigOperators RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Regularity of a loss and its gradient. The inner product specifies the derivative.
structure GReg (M m b : ℝ) (F : E → ℝ) (g : E → E) : Prop where
  nn : ∀ x, 0 ≤ F x
  grad : ∀ x, HasFDerivAt F (innerSL ℝ (g x)) x
  lip : ∀ x y, ‖g x - g y‖ ≤ M * ‖x - y‖
  diss : ∀ x, m * ‖x‖ ^ 2 - b ≤ ⟪x, g x⟫

noncomputable def gMean {n : ℕ} (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f i x

noncomputable def gWt (F : E → ℝ) (β : ℝ) (x : E) : ℝ := Real.exp (-β * F x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def gZ (F : E → ℝ) (β : ℝ) : ℝ := ∫ x, gWt F β x

noncomputable def gJ (F : E → ℝ) (β : ℝ) : ℝ := ∫ x, ‖x‖ ^ 2 * gWt F β x

noncomputable def gT (F : E → ℝ) (β : ℝ) : ℝ := ∫ x, F x * gWt F β x

noncomputable def gG (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (c : ℝ) : ℝ :=
  ∫ x : V, Real.exp (-c * ‖x‖ ^ 2)

structure GFinite (F : E → ℝ) (β : ℝ) : Prop where
  wt : Integrable (gWt F β)
  mom : Integrable (fun x => ‖x‖ ^ 2 * gWt F β x)
  loss : Integrable (fun x => F x * gWt F β x)
  pos : 0 < gZ F β

noncomputable def gLaw (F : E → ℝ) (β : ℝ) : Measure E :=
  volume.withDensity fun x => ENNReal.ofReal (gWt F β x / gZ F β)

-- [REPAIR] IMPLICIT_GUARD: L29-33 require n > 0 to form the sample mean, and L331-336 require d > 0 to form bβ/d.
-- [REPAIR] SAFE_GENERALIZATION: L20, L100-122 and L305-336. For each fixed sample the bound needs no i.i.d. sampling law, stochastic oracle or initialization hypotheses.
-- [REPAIR] SAFE_GENERALIZATION: L307,317,323-336. Weight, second moment and weighted loss integrability, positive mass, probability law, finite expectation and attainment of the minimum are proved as extra conclusions.
def claim_1 : Prop :=
  ∀ (d n : ℕ) (S : Type)
    (f : S → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M m b : ℝ),
    0 < d → 0 < n → 0 < M → 0 < m → 0 ≤ b →
    (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u, |f u 0| ≤ A ∧ ‖g u 0‖ ≤ B) →
    (∀ u, GReg M m b (f u) (g u)) →
    ∀ (z : Fin n → S) (β : ℝ), 2 / m ≤ β →
      let F := gMean (fun i => f (z i))
      GFinite F β ∧ IsProbabilityMeasure (gLaw F β) ∧ Integrable F (gLaw F β) ∧
      (∃ w, IsLeast (Set.range F) (F w)) ∧
      (∫ x, F x ∂gLaw F β) - sInf (Set.range F) ≤
        (d : ℝ) / (2 * β) * Real.log (Real.exp 1 * M / m * (b * β / (d : ℝ) + 1))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem g_mean {M m b : ℝ} {n : ℕ} (hn : 0 < n)
    (f : Fin n → E → ℝ) (g : Fin n → E → E)
    (h : ∀ i, GReg M m b (f i) (g i)) :
    ∃ G : E → E, GReg M m b (gMean f) G := by
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hr).le
  have hc (r : ℝ) : (n : ℝ)⁻¹ * (∑ _i : Fin n, r) = r := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hr.ne']
  refine ⟨fun x => (n : ℝ)⁻¹ • ∑ i, g i x, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x
    exact mul_nonneg hi (Finset.sum_nonneg fun i _ => (h i).nn x)
  · intro x
    have hs : HasFDerivAt (fun y => ∑ i, f i y) (∑ i, innerSL ℝ (g i x)) x :=
      HasFDerivAt.fun_sum fun i _ => (h i).grad x
    simp only [map_smulₛₗ _, RCLike.conj_to_real, map_sum]
    exact hs.const_mul (n : ℝ)⁻¹
  · intro x y
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
    refine le_trans ?_ (hc (M * ‖x - y‖)).le
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => (h i).lip x y)) hi
  · intro x
    rw [real_inner_smul_right, inner_sum]
    refine le_trans (hc (m * ‖x‖ ^ 2 - b)).symm.le ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).diss x) hi

-- Along the segment from x to y, subtract the affine and quadratic terms.
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem g_descent {M m b : ℝ} {F : E → ℝ} {g : E → E}
    (h : GReg M m b F g) (x y : E) :
    F y ≤ F x + ⟪g x, y - x⟫ + M / 2 * ‖y - x‖ ^ 2 := by
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let q := M / 2 * ‖y - x‖ ^ 2
  let r (t : ℝ) := F (p t) - t * ⟪g x, y - x⟫ - t ^ 2 * q
  have dr (t : ℝ) : HasDerivAt r
      (⟪g (p t), y - x⟫ - ⟪g x, y - x⟫ - 2 * t * q) t := by
    have dp : HasDerivAt p (y - x) t := AffineMap.hasDerivAt_lineMap
    have df : HasDerivAt (F ∘ p) ⟪g (p t), y - x⟫ t :=
      (h.grad (p t)).comp_hasDerivAt t dp
    have dsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (df.sub (hasDerivAt_mul_const ⟪g x, y - x⟫)).sub (dsq.mul_const q)
  have hr : AntitoneOn r (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (dr t).continuousAt.continuousWithinAt)
      (fun t _ => (dr t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hlen : ‖p t - x‖ = t * ‖y - x‖ := by
      rw [show p t = t • (y - x) + x from AffineMap.lineMap_apply_module' x y t,
        add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [(dr t).deriv, ← inner_sub_left, sub_nonpos]
    calc
      _ ≤ ‖g (p t) - g x‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ M * ‖p t - x‖ * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (h.lip (p t) x) (norm_nonneg _)
      _ = 2 * t * q := by rw [hlen]; unfold q; ring
  have hh := hr Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp [r, p, q] at hh
  linarith only [hh]

omit [MeasurableSpace E] [BorelSpace E] in
theorem g_smooth {M m b : ℝ} {F : E → ℝ} {g : E → E}
    (hM : 0 < M) (hm : 0 < m) (h : GReg M m b F g) :
    (∀ t : ℝ, 0 < t → t < 1 → ∀ x, F ((1 - t) • x) ≤
      F x + b * t - t * (m - M * t / 2) * ‖x‖ ^ 2) ∧
    (∃ a C : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ ^ 2 - C ≤ F x) ∧
    (∃ w, (∀ x, F w ≤ F x) ∧ ∀ x, F x ≤ F w + M / 2 * ‖x - w‖ ^ 2) := by
  have hs (t : ℝ) (ht : 0 < t) (_ : t < 1) (x : E) :
      F ((1 - t) • x) ≤ F x + b * t - t * (m - M * t / 2) * ‖x‖ ^ 2 := by
    have hd := g_descent h x ((1 - t) • x)
    have hstep : (1 - t) • x - x = -(t • x) := by
      rw [sub_smul, one_smul, sub_right_comm, sub_self, zero_sub]
    rw [hstep, inner_neg_right, real_inner_smul_right, real_inner_comm,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hd
    linarith only [hd, mul_le_mul_of_nonneg_left (h.diss x) ht.le]
  have hl : ∃ a C : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ ^ 2 - C ≤ F x := by
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min zero_lt_one (div_pos hm hM))
    obtain ⟨ht1, htm⟩ := lt_min_iff.mp ht'
    have hpos : 0 < m - M * t / 2 := by
      linarith only [hm, (lt_div_iff₀ hM).mp htm]
    refine ⟨t * (m - M * t / 2), b * t, mul_pos ht hpos, fun x => ?_⟩
    linarith only [h.nn ((1 - t) • x), hs t ht ht1 x]
  refine ⟨hs, hl, ?_⟩
  obtain ⟨a, C, ha, hlow⟩ := hl
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (h.grad x).continuousAt
  have hlim : Tendsto (fun x : E => ‖x‖ ^ 2) (cocompact E) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  have hcoercive : Tendsto F (cocompact E) atTop := by
    refine tendsto_atTop_mono hlow ?_
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ (-C) (hlim.const_mul_atTop ha)
  obtain ⟨w, hw⟩ := hc.exists_forall_le hcoercive
  have hloc : IsLocalMin F w := Filter.Eventually.of_forall hw
  have hz := hloc.hasFDerivAt_eq_zero (h.grad w)
  refine ⟨w, hw, fun x => ?_⟩
  have hinner : ⟪g w, x - w⟫ = 0 := DFunLike.congr_fun hz (x - w)
  simpa only [hinner, add_zero] using g_descent h w x

-- Quadratic growth dominates the weight at every positive inverse temperature.
-- Use half the temperature parameter to absorb the factor F in the integral.
theorem g_finite {F : E → ℝ} {β a C : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hc : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hb : ∀ x, a * ‖x‖ ^ 2 - C ≤ F x)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun x : E => Real.exp (-r * ‖x‖ ^ 2))) :
    GFinite F β := by
  have hwc (γ : ℝ) : Continuous (gWt F γ) :=
    ((continuous_const (y := -γ)).fun_mul hc).rexp
  have hwp (γ : ℝ) (x : E) : 0 ≤ gWt F γ x := (Real.exp_pos _).le
  have hw (γ : ℝ) (hγ : 0 < γ) : Integrable (gWt F γ) := by
    refine ((hi (γ * a) (mul_pos hγ ha)).const_mul (Real.exp (γ * C))).mono_nonneg
      (hwc γ).aestronglyMeasurable (ae_of_all _ (hwp γ)) (ae_of_all _ fun x => ?_)
    unfold gWt
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hb x) hγ.le]
  have hwβ := hw β hβ
  have hhalf : 0 < β / 2 := half_pos hβ
  have hl : Integrable (fun x => F x * gWt F β x) := by
    refine ((hw (β / 2) hhalf).div_const (β / 2)).mono_nonneg
      (hc.fun_mul (hwc β)).aestronglyMeasurable
      (ae_of_all _ fun x => mul_nonneg (hn x) (hwp β x)) (ae_of_all _ fun x => ?_)
    apply (le_div_iff₀ hhalf).2
    have hle : β / 2 * F x ≤ Real.exp (β / 2 * F x) := by
      linarith only [Real.add_one_le_exp (β / 2 * F x)]
    calc
      F x * gWt F β x * (β / 2) = β / 2 * F x * gWt F β x := by ring
      _ ≤ Real.exp (β / 2 * F x) * gWt F β x :=
        mul_le_mul_of_nonneg_right hle (hwp β x)
      _ = gWt F (β / 2) x := by
        unfold gWt
        rw [← Real.exp_add]
        congr 1
        ring
  refine ⟨hwβ, ?_, hl, ?_⟩
  · refine ((hl.add (hwβ.const_mul C)).div_const a).mono_nonneg
      (((continuous_norm (E := E)).fun_pow 2).fun_mul (hwc β)).aestronglyMeasurable
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hwp β x)) (ae_of_all _ fun x => ?_)
    change ‖x‖ ^ 2 * gWt F β x ≤ (F x * gWt F β x + C * gWt F β x) / a
    rw [le_div_iff₀ ha, ← add_mul]
    linarith only [mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (hb x)) (hwp β x)]
  · exact integral_pos_of_integrable_nonneg_ne_zero (hwc β) hwβ (hwp β)
      (x := (0 : E)) (Real.exp_pos _).ne'

-- Bernoulli's inequality controls the volume correction after multiplying
-- through by the positive determinant. Only a polynomial limit is needed.
theorem g_moment_limit (d : ℕ) (β M m b J Z : ℝ) (hZ : 0 < Z)
    (hp : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - β * b * t) * Z + β * t * (m - M * t / 2) * J ≤ ((1 - t) ^ d)⁻¹ * Z) :
    β * m * J ≤ (b * β + (d : ℝ)) * Z := by
  let P := fun t : ℝ => (1 - t) ^ d * (β * (m - M * t / 2) * J - β * b * Z)
  have hc : Continuous P := by unfold P; fun_prop
  have hl : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 (P 0)) := hc.continuousWithinAt
  have h0 : P 0 ≤ (d : ℝ) * Z := by
    apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hR := sub_pos.mpr ht.2
    have hD := pow_pos hR d
    have h1 := mul_le_mul_of_nonneg_left (hp t ht.1 ht.2) hD.le
    rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right
      (one_add_mul_sub_le_pow (show -1 ≤ 1 - t by linarith only [hR]) d) hZ.le
    apply le_of_mul_le_mul_left _ ht.1
    unfold P
    linarith only [h1, h2]
  simp only [P, mul_zero, zero_div, sub_zero, one_pow, one_mul] at h0
  linarith only [h0]

theorem g_moment_point {β M m b t r s y : ℝ} (hβ : 0 < β)
    (hy : y ≤ s + b * t - t * (m - M * t / 2) * r) :
    (1 - β * b * t) * Real.exp (-β * s) +
      β * t * (m - M * t / 2) * (r * Real.exp (-β * s)) ≤ Real.exp (-β * y) := by
  let u := -β * y - (-β * s)
  have hc : 1 - β * b * t + β * t * (m - M * t / 2) * r ≤ u + 1 := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hy hβ.le]
  calc
    _ = (1 - β * b * t + β * t * (m - M * t / 2) * r) * Real.exp (-β * s) := by ring
    _ ≤ Real.exp u * Real.exp (-β * s) :=
      mul_le_mul_of_nonneg_right (hc.trans (Real.add_one_le_exp u)) (Real.exp_pos _).le
    _ = Real.exp (-β * y) := by simp only [← Real.exp_add, u, sub_add_cancel]

theorem g_moment_integral (f j : E → ℝ) (a c u : ℝ) (hu : 0 < u)
    (hf : Integrable f) (hj : Integrable j)
    (hle : ∀ x, a * f x + c * j x ≤ f (u • x)) :
    a * (∫ x, f x) + c * (∫ x, j x) ≤ (u ^ Module.finrank ℝ E)⁻¹ * (∫ x, f x) := by
  have h1 := hf.const_mul a
  have h2 := hj.const_mul c
  have h3 : Integrable (fun x : E => f (u • x)) := hf.comp_smul hu.ne'
  have hint := integral_mono (h1.add h2) h3 hle
  rw [integral_add' h1 h2, integral_const_mul a f, integral_const_mul c j] at hint
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure E) f u (hR := hu.le)
  rw [smul_eq_mul] at he
  exact hint.trans_eq he

theorem g_moment {F : E → ℝ} {β M m b : ℝ} (hβ : 0 < β) (h : GFinite F β)
    (hs : ∀ t : ℝ, 0 < t → t < 1 → ∀ x, F ((1 - t) • x) ≤
      F x + b * t - t * (m - M * t / 2) * ‖x‖ ^ 2) :
    β * m * gJ F β ≤ (b * β + (Module.finrank ℝ E : ℝ)) * gZ F β := by
  refine g_moment_limit (Module.finrank ℝ E) β M m b (gJ F β) (gZ F β) h.pos ?_
  intro t ht ht'
  refine g_moment_integral (gWt F β) (fun x : E => ‖x‖ ^ 2 * gWt F β x)
    (1 - β * b * t) (β * t * (m - M * t / 2)) (1 - t) (sub_pos.mpr ht') h.wt h.mom ?_
  intro x
  exact g_moment_point (M := M) (m := m) (b := b) (t := t) (r := ‖x‖ ^ 2)
    (s := F x) (y := F ((1 - t) • x)) hβ (hs t ht ht' x)

-- Compare the Gibbs weight to a Gaussian rescaled to the same total mass.
theorem g_entropy_scalar {Z G : ℝ} (hZ : 0 < Z) (hG : 0 < G)
    (β c f s : ℝ) :
    β * (f * Real.exp (-β * f)) - c * (s * Real.exp (-β * f)) +
      (Real.log Z - Real.log G + 1) * Real.exp (-β * f) ≤
    Z / G * Real.exp (-c * s) := by
  let u := Real.log Z - Real.log G + (β * f - c * s)
  calc
    _ = (u + 1) * Real.exp (-β * f) := by dsimp [u]; ring
    _ ≤ Real.exp u * Real.exp (-β * f) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos _).le
    _ = _ := by
      have he : u + -β * f = Real.log Z - Real.log G + -c * s := by dsimp [u]; ring
      rw [← Real.exp_add, he, Real.exp_add, Real.exp_sub, Real.exp_log hZ, Real.exp_log hG]

theorem g_entropy {F : E → ℝ} {β c : ℝ}
    (h : GFinite F β)
    (hi : Integrable (fun x : E => Real.exp (-c * ‖x‖ ^ 2)))
    (hp : 0 < gG E c) :
    β * gT F β ≤ c * gJ F β + gZ F β * (Real.log (gG E c) - Real.log (gZ F β)) := by
  have ht := h.loss.const_mul β
  have hj := h.mom.const_mul c
  have hw := h.wt.const_mul (Real.log (gZ F β) - Real.log (gG E c) + 1)
  have hg := hi.const_mul (gZ F β / gG E c)
  have hint := integral_mono ((ht.sub hj).add hw) hg
    (fun x => g_entropy_scalar h.pos hp β c (F x) (‖x‖ ^ 2))
  rw [integral_add' (ht.sub hj) hw, integral_sub' ht hj, integral_const_mul β,
    integral_const_mul c, integral_const_mul (Real.log (gZ F β) - Real.log (gG E c) + 1),
    integral_const_mul (gZ F β / gG E c)] at hint
  change β * gT F β - c * gJ F β +
    (Real.log (gZ F β) - Real.log (gG E c) + 1) * gZ F β ≤
    gZ F β / gG E c * gG E c at hint
  rw [div_mul_cancel₀ _ hp.ne'] at hint
  linarith only [hint]

theorem g_law {F : E → ℝ} {β : ℝ}
    (hc : Continuous F) (h : GFinite F β) :
    IsProbabilityMeasure (gLaw F β) ∧ Integrable F (gLaw F β) ∧
    (∫ x, F x ∂gLaw F β) = gT F β / gZ F β := by
  have hw : Continuous (gWt F β) :=
    ((continuous_const (y := -β)).mul hc).rexp
  have hm : Measurable (fun x => ENNReal.ofReal (gWt F β x / gZ F β)) :=
    (hw.div_const _).measurable.ennreal_ofReal
  have ht : ∀ᵐ x ∂(volume : Measure E), ENNReal.ofReal (gWt F β x / gZ F β) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hn : ∀ x, 0 ≤ gWt F β x / gZ F β :=
    fun x => div_nonneg (Real.exp_pos (-β * F x)).le h.pos.le
  have he :
      (fun x => (ENNReal.ofReal (gWt F β x / gZ F β)).toReal • F x) =
      (fun x => F x * gWt F β x / gZ F β) := by
    funext x
    rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul, mul_comm, ← mul_div_assoc]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [gLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.wt.div_const (gZ F β)) (ae_of_all _ hn),
      integral_div]
    change ENNReal.ofReal (gZ F β / gZ F β) = 1
    rw [div_self h.pos.ne', ENNReal.ofReal_one]
  · rw [gLaw, integrable_withDensity_iff_integrable_smul' hm ht, he]
    exact h.loss.div_const _
  · rw [gLaw, integral_withDensity_eq_integral_toReal_smul hm ht, he]
    exact integral_div (gZ F β) (fun x => F x * gWt F β x)

-- The known value of the Gaussian integral is positive. In particular the integral
-- cannot be the zero returned outside the domain of Bochner integration.
theorem g_gauss_pos {c : ℝ} (hc : 0 < c) : 0 < gG E c := by
  rw [gG, GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos hc) _

theorem g_gauss_int {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E => Real.exp (-c * ‖x‖ ^ 2)) := by
  by_contra hn
  exact (g_gauss_pos (E := E) hc).ne' (integral_undef hn)

theorem g_gauss_diff {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Real.log (gG E c) - Real.log (gG E q) =
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (q / c) := by
  unfold gG
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc,
      GaussianFourier.integral_rexp_neg_mul_sq_norm hq,
      Real.log_rpow (div_pos Real.pi_pos hc), Real.log_rpow (div_pos Real.pi_pos hq),
      Real.log_div Real.pi_pos.ne' hc.ne', Real.log_div Real.pi_pos.ne' hq.ne',
      Real.log_div hq.ne' hc.ne']
  ring

-- Translate the Gaussian to the minimizer to bound the partition function.
theorem g_log_partition {F : E → ℝ} {β M : ℝ} {w : E}
    (hβ : 0 < β) (hM : 0 < M) (h : GFinite F β)
    (hw : ∀ x, F x ≤ F w + M / 2 * ‖x - w‖ ^ 2) :
    -β * F w + Real.log (gG E (β * M / 2)) ≤ Real.log (gZ F β) := by
  let q := β * M / 2
  have hq : 0 < q := by unfold q; positivity
  have hG := g_gauss_pos (E := E) hq
  have hI := (g_gauss_int (E := E) hq).comp_sub_right w
  have hL : Real.exp (-β * F w) * gG E q ≤ gZ F β := by
    calc
      _ = ∫ x : E, Real.exp (-β * F w) * Real.exp (-q * ‖x - w‖ ^ 2) := by
        rw [integral_const_mul, integral_sub_right_eq_self (μ := volume)
          (fun x : E => Real.exp (-q * ‖x‖ ^ 2)) w]
        rfl
      _ ≤ gZ F β := by
        refine integral_mono (hI.const_mul _) h.wt ?_
        intro x
        change Real.exp (-β * F w) * Real.exp (-q * ‖x - w‖ ^ 2) ≤ Real.exp (-β * F x)
        rw [← Real.exp_add, Real.exp_le_exp]
        unfold q
        linarith only [mul_le_mul_of_nonneg_left (hw x) hβ.le]
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hG) hL
  rw [Real.log_mul (Real.exp_pos _).ne' hG.ne', Real.log_exp] at hlog
  exact hlog

-- Choose the precision c so that c times the second moment is at most d/2.
theorem g_precision {β M m b d c J Z : ℝ}
    (hβ : 0 < β) (hM : 0 < M) (hm : 0 < m) (hb : 0 ≤ b) (hd : 0 < d)
    (hc : c = d * β * m / (2 * (b * β + d)))
    (hj : β * m * J ≤ (b * β + d) * Z) :
    c * J ≤ d / 2 * Z ∧
    1 + Real.log ((β * M / 2) / c) =
      Real.log (Real.exp 1 * M / m * (b * β / d + 1)) := by
  have hp : 0 < b * β + d := by positivity
  constructor
  · calc
      c * J = d / (2 * (b * β + d)) * (β * m * J) := by rw [hc]; ring
      _ ≤ d / (2 * (b * β + d)) * ((b * β + d) * Z) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ = d / 2 * Z := by field_simp
  · have hcp : 0 < c := by rw [hc]; positivity
    have he : Real.exp 1 * M / m * (b * β / d + 1) =
        Real.exp 1 * ((β * M / 2) / c) := by
      rw [hc]
      field_simp
    rw [he, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]

theorem g_combine {β d s L J Z T c A B : ℝ}
    (hβ : 0 < β) (hZ : 0 < Z)
    (hJ : c * J ≤ d / 2 * Z)
    (ht : β * T ≤ c * J + Z * (A - Real.log Z))
    (hl : -β * s + B ≤ Real.log Z)
    (hG : A - B = d / 2 * L) :
    T / Z - s ≤ d / (2 * β) * (1 + L) := by
  have h1 : A - Real.log Z ≤ d / 2 * L + β * s := by linarith only [hl, hG]
  have h2 := ht.trans (add_le_add hJ (mul_le_mul_of_nonneg_left h1 hZ.le))
  rw [sub_le_iff_le_add, div_le_iff₀ hZ]
  apply le_of_mul_le_mul_left _ hβ
  calc
    _ ≤ _ := h2
    _ = β * ((d / (2 * β) * (1 + L) + s) * Z) := by field_simp; ring

-- The comparison and scaling arguments only need a positive inverse temperature.
theorem g_bound {F : E → ℝ} {g : E → E} {β M m b : ℝ}
    (hd : 0 < (Module.finrank ℝ E : ℝ)) (hβ : 0 < β)
    (hM : 0 < M) (hm : 0 < m) (hb : 0 ≤ b) (h : GReg M m b F g) :
    GFinite F β ∧ IsProbabilityMeasure (gLaw F β) ∧ Integrable F (gLaw F β) ∧
    (∃ w, IsLeast (Set.range F) (F w)) ∧
    (∫ x, F x ∂gLaw F β) - sInf (Set.range F) ≤
      (Module.finrank ℝ E : ℝ) / (2 * β) *
        Real.log (Real.exp 1 * M / m * (b * β / (Module.finrank ℝ E : ℝ) + 1)) := by
  obtain ⟨hs, ⟨a, C, ha, hl⟩, ⟨w, hw, hu⟩⟩ := g_smooth hM hm h
  have hmin : IsLeast (Set.range F) (F w) := by
    refine ⟨⟨w, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hw x
  have hcon : Continuous F := continuous_iff_continuousAt.2 fun x => (h.grad x).continuousAt
  have hi := g_finite hβ ha hcon h.nn hl (fun _ hr => g_gauss_int hr)
  obtain ⟨hp, hiF, he⟩ := g_law hcon hi
  refine ⟨hi, hp, hiF, ⟨w, hmin⟩, ?_⟩
  rw [he, hmin.csInf_eq]
  let d := (Module.finrank ℝ E : ℝ)
  let c := d * β * m / (2 * (b * β + d))
  have hc : 0 < c := by unfold c d; positivity
  have hq : 0 < β * M / 2 := by positivity
  have hj := g_moment hβ hi hs
  obtain ⟨hJ, hlog⟩ := g_precision (c := c) hβ hM hm hb hd rfl hj
  have ht := g_entropy hi (g_gauss_int hc) (g_gauss_pos hc)
  have hZ := g_log_partition hβ hM hi hu
  have hG := g_gauss_diff (E := E) hc hq
  rw [← hlog]
  exact g_combine hβ hi.pos hJ ht hZ hG

theorem prove_claim_1 : claim_1 := by
  intro d n S f g M m b hd hn hM hm hb _hAB h z β hβ
  have hpos : 0 < β := lt_of_lt_of_le (div_pos (by norm_num) hm) hβ
  obtain ⟨G, hG⟩ := g_mean hn (fun i => f (z i)) (fun i => g (z i)) (fun i => h (z i))
  have hdim : 0 < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hd
  have hbound := g_bound hdim hpos hM hm hb hG
  rw [finrank_euclideanSpace_fin] at hbound
  exact hbound

end Audit.A11420
