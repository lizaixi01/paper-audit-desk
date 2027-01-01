import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11442

open Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def o109grad (F : Set E) (R : E → ℝ) (p : E →L[ℝ] ℝ) (x : E) : Prop :=
  ∀ u ∈ F, HasDerivWithinAt (fun s : ℝ => R ((1 - s) • x + s • u))
    (p (u - x)) (Set.Ici 0) 0

noncomputable def o109D (R : E → ℝ) (p : E →L[ℝ] ℝ) (u x : E) : ℝ :=
  R u - R x - p (u - x)

def o109prox (F : Set E) (R : E → ℝ) (p : E →L[ℝ] ℝ)
    (x y : E) (z : E →L[ℝ] ℝ) (η : ℝ) : Prop :=
  ∀ u ∈ F, η * z y + o109D R p y x ≤ η * z u + o109D R p u x

-- [REPAIR] SAFE_GENERALIZATION: Index round one by 0. Allow any realized dual sequences, including all adaptive plays with M 0 = 0. No convex restriction on the set of losses or completeness is needed.
-- [REPAIR] SAFE_GENERALIZATION: The regularizer needs only feasible right derivatives at the Bregman base points used by the updates. No derivative is required at predictions or at the final unused base.
-- [REPAIR] SAFE_GENERALIZATION: Quantify over arbitrary minimizing runs and upper bounds U on the regularizer. Its attained maximum is allowed. Also prove the sharper comparator-dependent bound.
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Set E)
    (R : E → ℝ), StrongConvexOn F 1 R →
    ∀ (T : ℕ) (η : ℝ), 0 < η →
    ∀ (x M p : ℕ → E →L[ℝ] ℝ) (f g : ℕ → E),
      M 0 = 0 → f 0 = g 0 → (∀ v ∈ F, R (g 0) ≤ R v) →
      (∀ t ≤ T, g t ∈ F) → (∀ t < T, f t ∈ F) →
      (∀ t < T, o109grad F R (p t) (g t)) →
      (∀ t < T, o109prox F R (p t) (g t) (g (t+1)) (x t) η) →
      (∀ t < T, 0 < t → o109prox F R (p t) (g t) (f t) (M t) η) →
      ∀ u ∈ F,
        (∑ t ∈ Finset.range T, x t (f t)) - (∑ t ∈ Finset.range T, x t u) ≤
          η⁻¹ * (R u - R (g 0)) + (η / 2) * ∑ t ∈ Finset.range T, ‖x t - M t‖^2 ∧
        ∀ U : ℝ, (∀ v ∈ F, R v ≤ U) →
          (∑ t ∈ Finset.range T, x t (f t)) - (∑ t ∈ Finset.range T, x t u) ≤
            η⁻¹ * (U - R (g 0)) + (η / 2) * ∑ t ∈ Finset.range T, ‖x t - M t‖^2

theorem o109sc (F : Set E) (R : E → ℝ) (p : E →L[ℝ] ℝ) (x u : E)
    (h : StrongConvexOn F 1 R) (hx : x ∈ F) (hu : u ∈ F) (hd : o109grad F R p x) :
    ‖u - x‖ ^ 2 / 2 ≤ o109D R p u x := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hd u hu)
  rw [Ici_sdiff_left] at hslope
  have hzero : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbound : Tendsto (fun t : ℝ => R u - R x - (1 - t) * (‖u - x‖ ^ 2 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (R u - R x - ‖u - x‖ ^ 2 / 2)) := by
    simpa only [sub_zero, one_mul] using
      (tendsto_const_nhds (x := R u - R x)).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (‖u - x‖ ^ 2 / 2))
  have hlim : p (u - x) ≤ R u - R x - ‖u - x‖ ^ 2 / 2 := by
    refine le_of_tendsto_of_tendsto hslope hbound ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hc := h.2 hx hu (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [smul_eq_mul, smul_eq_mul, norm_sub_rev x u] at hc
    simp only [slope_def_field, sub_zero, one_smul, zero_smul, add_zero]
    apply (div_le_iff₀ ht.1).mpr
    linarith only [hc]
  unfold o109D
  linarith only [hlim]

theorem o109strongmin (F : Set E) (R : E → ℝ) (p z : E →L[ℝ] ℝ) (g f y : E) (η : ℝ)
    (hs : StrongConvexOn F 1 R) (hf : f ∈ F) (hy : y ∈ F) (hm : o109prox F R p g f z η) :
    η * z (f - y) ≤ o109D R p y g - ‖y - f‖ ^ 2 / 2 - o109D R p f g := by
  have hzero : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbound : Tendsto (fun s : ℝ => (1 - s) * (‖y - f‖ ^ 2 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (‖y - f‖ ^ 2 / 2)) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (‖y - f‖ ^ 2 / 2)
  have hlim : ‖y - f‖ ^ 2 / 2 ≤ o109D R p y g - o109D R p f g - η * z (f - y) := by
    refine le_of_tendsto hbound ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s h
    have hc := hs.2 hf hy (sub_nonneg.mpr h.2.le) h.1.le (sub_add_cancel 1 s)
    have hopt := hm _ (hs.1 hf hy (sub_nonneg.mpr h.2.le) h.1.le (sub_add_cancel 1 s))
    rw [smul_eq_mul, smul_eq_mul, norm_sub_rev f y] at hc
    refine le_of_mul_le_mul_left ?_ h.1
    simp only [o109D, map_sub, map_add, map_smul, smul_eq_mul] at hopt ⊢
    linarith only [hc, hopt]
  linarith only [hlim]

theorem o109var (F : Set E) (R : E → ℝ) (q p : E →L[ℝ] ℝ) (y u : E)
    (hc : Convex ℝ F) (hy : y ∈ F) (hu : u ∈ F) (hd : o109grad F R p y)
    (hmin : ∀ v ∈ F, R y + q y ≤ R v + q v) :
    0 ≤ p (u - y) + q (u - y) := by
  suffices h : -q (u - y) ≤ p (u - y) by linarith only [h]
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hd u hu).Ioi_of_Ici)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  have hv : (1 - s) • y + s • u ∈ F :=
    hc hy hu (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
  have hm := hmin _ hv
  simp only [map_add, map_smul, smul_eq_mul] at hm
  simp only [slope_def_field, sub_zero, one_smul, zero_smul, add_zero, map_sub]
  apply (le_div_iff₀ hs.1).mpr
  linarith only [hm]

theorem o109three (F : Set E) (R : E → ℝ) (p q z : E →L[ℝ] ℝ) (g y u : E) (η : ℝ)
    (hc : Convex ℝ F) (hy : y ∈ F) (hu : u ∈ F) (hd : o109grad F R q y)
    (hp : o109prox F R p g y z η) :
    η * z (y - u) ≤ o109D R p u g - o109D R q u y - o109D R p y g := by
  let a : E →L[ℝ] ℝ := η • z - p
  have ha (v : E) : a v = η * z v - p v := by simp [a, smul_eq_mul]
  have hmin : ∀ v ∈ F, R y + a y ≤ R v + a v := by
    intro v hv
    have h := hp v hv
    simp only [o109D, map_sub] at h
    rw [ha, ha]
    linarith only [h]
  have hvar := o109var F R a q y u hc hy hu hd hmin
  rw [ha] at hvar
  simp only [o109D, map_sub] at hvar ⊢
  linarith only [hvar]

theorem o109step (R : E → ℝ) (p z m : E →L[ℝ] ℝ) (g f y u : E) (η d : ℝ)
    (hf : η * m (f - y) ≤ o109D R p y g - ‖y-f‖ ^ 2 / 2 - o109D R p f g)
    (hy : η * z (y - u) ≤ o109D R p u g - d - o109D R p y g)
    (hp : 0 ≤ o109D R p f g) :
    η * (z f - z u) ≤ o109D R p u g - d + η ^ 2 / 2 * ‖z - m‖ ^ 2 := by
  have herr : η * (z - m) (f - y) ≤ η ^ 2 / 2 * ‖z - m‖ ^ 2 + ‖y - f‖ ^ 2 / 2 := by
    calc
      _ ≤ |η * (z - m) (f - y)| := le_abs_self _
      _ ≤ |η| * (‖z - m‖ * ‖y - f‖) := by
        rw [abs_mul, ← Real.norm_eq_abs ((z - m) (f - y)), norm_sub_rev y f]
        exact mul_le_mul_of_nonneg_left ((z - m).le_opNorm _) (abs_nonneg _)
      _ ≤ _ := by
        have hs := sq_nonneg (|η| * ‖z - m‖ - ‖y - f‖)
        rw [sub_sq, mul_pow, sq_abs] at hs
        linarith only [hs]
  rw [map_sub] at hf hy
  rw [sub_apply, map_sub, map_sub] at herr
  linarith only [hf, hy, hp, herr]

theorem o109sum (a b e D : ℕ → ℝ) (η d : ℝ) (T : ℕ)
    (hp : 0 < η) (h0 : D 0 ≤ d) (ht : D T = 0)
    (hstep : ∀ t < T, η * (a t - b t) ≤ D t - D (t+1) + η^2 / 2 * e t) :
    (∑ t ∈ Finset.range T, a t) - (∑ t ∈ Finset.range T, b t) ≤
      η⁻¹ * d + η / 2 * ∑ t ∈ Finset.range T, e t := by
  have hh := Finset.sum_le_sum (s := Finset.range T)
    (fun t ht => hstep t (Finset.mem_range.mp ht))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' D, ← Finset.mul_sum, ht, sub_zero] at hh
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, ← mul_assoc, ← mul_div_assoc, ← sq]
  exact hh.trans (add_le_add_left h0 _)

theorem prove_claim_1 : claim_1 := by
  intro E _ _ F R hs T η hη x M p f g hm hf0 hmin hg hf hd hx hmstep u hu
  let D := fun t => if t < T then o109D R (p t) u (g t) else 0
  have h0 : D 0 ≤ R u - R (g 0) := by
    dsimp [D]
    split
    · rename_i h
      have v := o109var F R 0 (p 0) (g 0) u hs.1 (hg 0 (Nat.zero_le _)) hu
        (hd 0 h) (fun y hy => by simpa using hmin y hy)
      simp only [zero_apply, add_zero] at v
      exact sub_le_self _ v
    · exact sub_nonneg.mpr (hmin u hu)
  have hstep (t : ℕ) (ht : t < T) :
      η * (x t (f t) - x t u) ≤ D t - D (t+1) + η^2 / 2 * ‖x t - M t‖^2 := by
    have hgt := hg t ht.le
    have hgy := hg (t+1) ht
    have hp (v : E) (hv : v ∈ F) : 0 ≤ o109D R (p t) v (g t) :=
      le_trans (by positivity) (o109sc F R _ _ v hs hgt hv (hd t ht))
    have hprox : o109prox F R (p t) (g t) (f t) (M t) η := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst t
        intro v hv
        rw [hm, hf0]
        simpa [o109D] using hp v hv
      · exact hmstep t ht h
    have he : η * x t (g (t+1) - u) ≤
        o109D R (p t) u (g t) - D (t+1) - o109D R (p t) (g (t+1)) (g t) := by
      by_cases h : t+1 < T
      · rw [show D (t+1) = o109D R (p (t+1)) u (g (t+1)) from ite_eq_left h]
        exact o109three F R _ _ _ _ _ _ _ hs.1 hgy hu (hd (t+1) h) (hx t ht)
      · have a := hx t ht u hu
        rw [map_sub, show D (t+1) = 0 from ite_eq_right h]
        linarith only [a]
    rw [show D t = o109D R (p t) u (g t) from ite_eq_left ht]
    exact o109step R (p t) (x t) (M t) (g t) (f t) (g (t+1)) u η _
      (o109strongmin F R _ _ _ _ _ η hs (hf t ht) hgy hprox) he (hp _ (hf t ht))
  have h := o109sum (fun t => x t (f t)) (fun t => x t u) (fun t => ‖x t - M t‖^2)
    D η _ T hη h0 (by simp [D]) hstep
  refine ⟨h, fun U hU => h.trans ?_⟩
  gcongr
  exact hU u hu

end Audit.A11442
