import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11173

open Filter Set
open scoped Topology

-- Lu, Freund and Nesterov, arXiv 1610.05708v3, Theorem 3.1.
-- A differential is the covector v ↦ ⟪∇f(x), v⟫. Only feasible directions matter.
noncomputable def pgD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (dh : E → E →L[ℝ] ℝ) (y x : E) : ℝ :=
  h y - h x - dh x (y - x)

theorem pgSegment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) :
    x + t • (y - x) = (1 - t) • x + t • y := by
  rw [smul_sub, sub_smul, one_smul]
  abel

theorem pgSlope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hc : Convex ℝ Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    {f : E → ℝ} {g : E →L[ℝ] ℝ} (hd : HasFDerivWithinAt f g Q x) :
    Tendsto (fun t : ℝ => (f (x + t • (y - x)) - f x) / t)
      (𝓝[>] 0) (𝓝 (g (y - x))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto (fun t : ℝ => t • (y - x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.smul_const (y - x)
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (y - x) ∈ Q := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t h
    rw [pgSegment]
    exact hc hx hy (sub_nonneg.mpr h.2.le) h.1.le (sub_add_cancel 1 t)
  have hl : Tendsto (fun t : ℝ => t⁻¹ • (t • (y - x))) (𝓝[>] 0) (𝓝 (y - x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t h
    exact (inv_smul_smul₀ h.1.ne' (y - x)).symm
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    hd.lim (c := fun t : ℝ => t⁻¹) hz hm hl

theorem pgSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} (hc : ConvexOn ℝ Q f)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    {g : E →L[ℝ] ℝ} (hd : HasFDerivWithinAt f g Q x) :
    g (y - x) ≤ f y - f x := by
  apply le_of_tendsto (pgSlope hc.1 hx hy hd)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [div_le_iff₀ ht.1, pgSegment]
  have h := hc.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h
  linarith only [h]

-- First prove Jensen in the relative interior, then use continuity on all of Q.
-- This does not require continuity of the derivative, even at the boundary.
theorem pgConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hc : Convex ℝ Q)
    {f : E → ℝ} (hf : ContinuousOn f Q) (g : E → E →L[ℝ] ℝ)
    (hs : ∀ x ∈ intrinsicInterior ℝ Q, ∀ y ∈ intrinsicInterior ℝ Q,
      g x (y - x) ≤ f y - f x) : ConvexOn ℝ Q f := by
  refine convexOn_iff_forall_pos.mpr ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have dense : ∀ z ∈ Q, z ∈ closure (intrinsicInterior ℝ Q) := by
    intro z hz
    obtain ⟨w, hw⟩ := (intrinsicInterior_nonempty hc).mpr ⟨z, hz⟩
    exact closure_mono
      (hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hw
        (subset_intrinsicClosure hz))
      (segment_subset_closure_openSegment (right_mem_segment ℝ w z))
  obtain ⟨u, hu, tu⟩ := mem_closure_iff_seq_limit.mp (dense x hx)
  obtain ⟨v, hv, tv⟩ := mem_closure_iff_seq_limit.mp (dense y hy)
  have cont : ∀ {w : ℕ → E} {z : E}, z ∈ Q → Tendsto w atTop (𝓝 z) →
      (∀ i, w i ∈ Q) → Tendsto (fun i => f (w i)) atTop (𝓝 (f z)) := by
    intro w z hz tw hw
    exact (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tw, Eventually.of_forall hw⟩)
  have fu := cont hx tu (fun i => intrinsicInterior_subset (hu i))
  have fv := cont hy tv (fun i => intrinsicInterior_subset (hv i))
  have fw := cont (hc hx hy ha.le hb.le hab)
    (((tendsto_const_nhds (x := a)).smul tu).add ((tendsto_const_nhds (x := b)).smul tv))
    (fun i => hc (intrinsicInterior_subset (hu i)) (intrinsicInterior_subset (hv i))
      ha.le hb.le hab)
  refine le_of_tendsto_of_tendsto' fw
    (((tendsto_const_nhds (x := a)).smul fu).add ((tendsto_const_nhds (x := b)).smul fv)) ?_
  intro i
  let z := a • u i + b • v i
  have hz : z ∈ intrinsicInterior ℝ Q :=
    hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior (hu i)
      (subset_intrinsicClosure (intrinsicInterior_subset (hv i))) ⟨a, b, ha, hb, hab, rfl⟩
  have h₁ := mul_le_mul_of_nonneg_left (hs z hz (u i) (hu i)) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (hs z hz (v i) (hv i)) hb.le
  have h₃ : g z z = a * g z (u i) + b * g z (v i) := by
    change g z (a • u i + b • v i) = _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [map_sub] at h₁ h₂
  change f z ≤ a * f (u i) + b * f (v i)
  linarith only [h₁, h₂, h₃, congrArg (fun t => t * g z z) hab,
    congrArg (fun t => t * f z) hab]


-- Tseng's three-point property, including an arbitrary convex model term.
-- The minimizer is y, the previous point is z, and x is any feasible comparator.
theorem pgThree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {h φ : E → ℝ} {dh : E → E →L[ℝ] ℝ}
    {z y x : E} (hy : y ∈ Q) (hx : x ∈ Q) {L : ℝ}
    (hd : HasFDerivWithinAt h (dh y) Q y)
    (hc : ConvexOn ℝ Q φ)
    (hm : ∀ w ∈ Q, φ y + L * pgD h dh y z ≤ φ w + L * pgD h dh w z) :
    φ y + L * pgD h dh y z + L * pgD h dh x y ≤ φ x + L * pgD h dh x z := by
  have hv : φ y - φ x + L * dh z (x - y) ≤ L * dh y (x - y) := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := L)).mul (pgSlope hc.1 hy hx hd))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [← mul_div_assoc, le_div_iff₀ ht.1]
    have hφ := hc.2 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← pgSegment, smul_eq_mul, smul_eq_mul] at hφ
    have hw := hm (y + t • (x - y)) (by
      rw [pgSegment]
      exact hc.1 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t))
    unfold pgD at hw
    rw [show y + t • (x - y) - z = (y - z) + t • (x - y) by abel,
      map_add, map_smul, smul_eq_mul] at hw
    linarith only [hw, hφ]
  unfold pgD
  rw [show x - z = (y - z) + (x - y) by abel, map_add]
  linarith only [hv]

theorem pgAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hc : Convex ℝ Q) (c : ℝ) (g : E →L[ℝ] ℝ) (z : E) :
    ConvexOn ℝ Q (fun w => c + g (w - z)) := by
  refine ⟨hc, ?_⟩
  intro u _ v _ a b _ _ hab
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  linarith only [congrArg (fun t => t * c) hab, congrArg (fun t => t * g z) hab]


-- [REPAIR] At μ=L the printed ratio divides by zero. pgLimitL gives the left limit zero.
-- [REPAIR] For μ>L the relative bounds force D=0. At μ=2L and even k the quotient is 0/0.
-- [REPAIR] Use zero there too, extending the identically zero quotient for fixed D=0.
noncomputable def pgRate (L μ D : ℝ) (k : ℕ) : ℝ :=
  if μ = 0 then L / k * D
  else if L ≤ μ then 0
  else μ * D / ((1 + μ / (L - μ)) ^ k - 1)

noncomputable def pgSum (q : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, q ^ i

theorem pgSumLower {q : ℝ} (hq : 1 ≤ q) (k : ℕ) : (k : ℝ) ≤ pgSum q k := by
  induction k with
  | zero => simp [pgSum]
  | succ n ih =>
    unfold pgSum at *
    rw [Finset.sum_range_succ, Nat.cast_succ]
    exact add_le_add ih (one_le_pow₀ hq)

theorem pgAsSum {L μ : ℝ} (hμ : 0 ≤ μ) (hu : μ < L) (D : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    pgRate L μ D k = (L - μ) * D / pgSum (1 + μ / (L - μ)) k := by
  by_cases he : μ = 0
  · subst μ
    simp [pgRate, pgSum, div_mul_eq_mul_div]
  have hp : 0 < L - μ := sub_pos.mpr hu
  have hr : 0 < μ / (L - μ) := div_pos (lt_of_le_of_ne hμ (Ne.symm he)) hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hq : 1 ≤ 1 + μ / (L - μ) := le_add_of_nonneg_right hr.le
  have hs := hk'.trans_le (pgSumLower hq k)
  have hg : (1 + μ / (L - μ)) ^ k - 1 =
      pgSum (1 + μ / (L - μ)) k * (μ / (L - μ)) := by
    rw [← geom_sum_mul, add_sub_cancel_left]
    rfl
  rw [pgRate, ite_eq_right he, ite_eq_right (not_le.mpr hu), hg]
  rw [div_eq_div_iff (mul_pos hs hr).ne' hs.ne']
  field_simp

theorem pgSandwich {L μ D : ℝ} (hμ : 0 ≤ μ) (hu : μ < L) (hd : 0 ≤ D)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ pgRate L μ D k ∧ pgRate L μ D k ≤ (L - μ) / k * D := by
  have hp := sub_pos.mpr hu
  have hq : 1 ≤ 1 + μ / (L - μ) :=
    le_add_of_nonneg_right (div_nonneg hμ hp.le)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hs := pgSumLower hq k
  rw [pgAsSum hμ hu D hk, div_mul_eq_mul_div]
  exact ⟨div_nonneg (mul_nonneg hp.le hd) (hk'.le.trans hs),
    div_le_div_of_nonneg_left (mul_nonneg hp.le hd) hk' hs⟩

-- Verify the actual one-sided limits of the printed fraction.
theorem pgLimitZero {L : ℝ} (hL : 0 < L) (D : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun μ : ℝ => μ * D / ((1 + μ / (L - μ)) ^ k - 1))
      (𝓝[>] 0) (𝓝 (L / k * D)) := by
  have hu : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv := (tendsto_const_nhds (x := L)).sub hu
  have hq := (tendsto_const_nhds (x := (1 : ℝ))).add
    (hu.div hv (by simpa using hL.ne'))
  have hs : Continuous (fun q : ℝ => pgSum q k) :=
    continuous_finsetSum _ (fun i _ => continuous_pow i)
  have ht := (hs.tendsto _).comp hq
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hw := (hv.mul (tendsto_const_nhds (x := D))).div ht (by simpa [pgSum] using hk'.ne')
  have hw' : Tendsto (fun μ : ℝ => (L - μ) * D / pgSum (1 + μ / (L - μ)) k)
      (𝓝[>] 0) (𝓝 (L / k * D)) := by
    simpa [Function.comp_def, pgSum, div_mul_eq_mul_div] using! hw
  apply hw'.congr'
  filter_upwards [Ioo_mem_nhdsGT hL] with μ hm
  rw [← pgAsSum hm.1.le hm.2 D hk, pgRate, ite_eq_right hm.1.ne', ite_eq_right (not_le.mpr hm.2)]

theorem pgLimitL {L D : ℝ} (hL : 0 < L) (hd : 0 ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun μ : ℝ => μ * D / ((1 + μ / (L - μ)) ^ k - 1))
      (𝓝[<] L) (𝓝 0) := by
  have hu : Tendsto (fun μ : ℝ => μ) (𝓝[<] L) (𝓝 L) := nhdsWithin_le_nhds
  have hv : Tendsto (fun μ : ℝ => (L - μ) / k * D) (𝓝[<] L) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := L)).sub hu).div_const (k : ℝ)).mul
      (tendsto_const_nhds (x := D))
  have hm : ∀ᶠ μ : ℝ in 𝓝[<] L, 0 ≤ μ * D / ((1 + μ / (L - μ)) ^ k - 1) ∧
      μ * D / ((1 + μ / (L - μ)) ^ k - 1) ≤ (L - μ) / k * D := by
    filter_upwards [Ioo_mem_nhdsLT hL] with μ hi
    simpa only [pgRate, ite_eq_right hi.1.ne', ite_eq_right (not_le.mpr hi.2)] using
      pgSandwich hi.1.le hi.2 hd hk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (hm.mono fun _ h => h.1) (hm.mono fun _ h => h.2)

-- Weighted telescoping with the last objective value already substituted.
theorem pgWeighted {L μ : ℝ} (hμ : 0 ≤ μ) (hu : μ < L)
    (F D : ℕ → ℝ) (hF : Antitone F)
    (hs : ∀ i, F (i + 1) ≤ (L - μ) * D i - L * D (i + 1)) (k : ℕ) :
    let q := 1 + μ / (L - μ)
    pgSum q k * F k + q ^ k * (L - μ) * D k ≤ (L - μ) * D 0 := by
  intro q
  have hp := sub_pos.mpr hu
  have hq : 1 ≤ q := le_add_of_nonneg_right (div_nonneg hμ hp.le)
  have hqL : q * (L - μ) = L := by
    unfold q
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne', sub_add_cancel]
  induction k with
  | zero => simp [pgSum]
  | succ i ih =>
    have hpow : 0 ≤ q ^ i := le_trans zero_le_one (one_le_pow₀ hq)
    have hsum : 0 ≤ pgSum q i := (Nat.cast_nonneg i).trans (pgSumLower hq i)
    have h₁ := mul_le_mul_of_nonneg_left (hF (Nat.le_succ i)) hsum
    have h₂ := mul_le_mul_of_nonneg_left (hs i) hpow
    rw [show pgSum q (i + 1) = pgSum q i + q ^ i by
      unfold pgSum
      rw [Finset.sum_range_succ], pow_succ, mul_assoc (q ^ i) q, hqL]
    linarith only [h₁, h₂, ih]



-- The two inequalities in Definitions 1.1 and 1.2 are imposed only on relint Q.
def pgRelative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (f h : E → ℝ) (df dh : E → E →L[ℝ] ℝ) (L μ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    f y ≤ f x + df x (y - x) + L * pgD h dh y x ∧
    f x + df x (y - x) + μ * pgD h dh y x ≤ f y

theorem pgExtend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f h : E → ℝ} {df dh : E → E →L[ℝ] ℝ}
    {L μ : ℝ} (hc : Convex ℝ Q)
    (hf : ∀ x ∈ Q, HasFDerivWithinAt f (df x) Q x)
    (hh : ∀ x ∈ Q, HasFDerivWithinAt h (dh x) Q x)
    (hr : pgRelative (intrinsicInterior ℝ Q) f h df dh L μ) :
    pgRelative Q f h df dh L μ := by
  have h₁ : ∀ x ∈ Q, HasFDerivWithinAt (L • h - f) (L • dh x - df x) Q x :=
    fun x hx => ((hh x hx).const_smul L).sub (hf x hx)
  have h₂ : ∀ x ∈ Q, HasFDerivWithinAt (f - μ • h) (df x - μ • dh x) Q x :=
    fun x hx => (hf x hx).sub ((hh x hx).const_smul μ)
  have c₁ : ConvexOn ℝ Q (L • h - f) := by
    apply pgConvex hc (fun x hx => (h₁ x hx).continuousWithinAt) (fun x => L • dh x - df x)
    intro x hx y hy
    have he := (hr x hx y hy).1
    unfold pgD at he
    simp only [Pi.sub_apply, Pi.smul_apply, sub_apply,
      smul_apply, smul_eq_mul]
    linarith only [he]
  have c₂ : ConvexOn ℝ Q (f - μ • h) := by
    apply pgConvex hc (fun x hx => (h₂ x hx).continuousWithinAt) (fun x => df x - μ • dh x)
    intro x hx y hy
    have he := (hr x hx y hy).2
    unfold pgD at he
    simp only [Pi.sub_apply, Pi.smul_apply, sub_apply,
      smul_apply, smul_eq_mul]
    linarith only [he]
  intro x hx y hy
  have hu := pgSupport c₁ hx hy (h₁ x hx)
  have hl := pgSupport c₂ hx hy (h₂ x hx)
  simp only [Pi.sub_apply, Pi.smul_apply, sub_apply,
    smul_apply, smul_eq_mul] at hu hl
  unfold pgD
  constructor <;> linarith only [hu, hl]

-- Algorithm 1, including feasibility, arbitrary initialization, and the
-- literal subproblem minimum against each feasible point.
def pgRun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (f h : E → ℝ) (df dh : E → E →L[ℝ] ℝ) (L : ℝ) (X : ℕ → E) : Prop :=
  (∀ i, X i ∈ Q) ∧ ∀ i, ∀ w ∈ Q,
    f (X i) + df (X i) (X (i + 1) - X i) + L * pgD h dh (X (i + 1)) (X i) ≤
    f (X i) + df (X i) (w - X i) + L * pgD h dh w (X i)

-- [REPAIR] The covector proof covers finite-dimensional normed spaces.
-- For a given run no global solver is needed. Closedness of Q and a convexity premise
-- for f are unnecessary. A run is quantified universally, including all ties.
-- [REPAIR] Theorem 3.1 permits μ≥L. At μ=L use the left limit zero proved by pgLimitL.
-- [REPAIR] For μ>L, μD≤LD and D≥0 force D=0. At μ=2L and even k, q=L/(L−μ)=−1 and q^k−1=0.
-- [REPAIR] Resolve this additional 0/0 by extending the zero rate. The first step is optimal
-- for all μ≥L by the one-step bound, independently of any convention for division by zero.
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (f h : E → ℝ) (df dh : E → E →L[ℝ] ℝ) (L μ : ℝ) (X : ℕ → E),
    0 < L → 0 ≤ μ → ConvexOn ℝ Q h →
    (∀ x ∈ Q, HasFDerivWithinAt f (df x) Q x) →
    (∀ x ∈ Q, HasFDerivWithinAt h (dh x) Q x) →
    pgRelative (intrinsicInterior ℝ Q) f h df dh L μ →
    pgRun Q f h df dh L X →
    Antitone (fun k => f (X k)) ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Q,
      f (X k) - f x ≤ pgRate L μ (pgD h dh x (X 0)) k ∧
      pgRate L μ (pgD h dh x (X 0)) k ≤ (L - μ) / k * pgD h dh x (X 0)

theorem prove_claim_1 : claim_1 := by
  intro E _ _ _ Q f h df dh L μ X hL hμ hc hf hh hr run
  have rel := pgExtend hc.1 hf hh hr
  have hn : ∀ y ∈ Q, ∀ x ∈ Q, 0 ≤ pgD h dh x y := by
    intro y hy x hx
    exact sub_nonneg.mpr (pgSupport hc hy hx (hh y hy))
  have step : ∀ i, ∀ x ∈ Q,
      f (X (i + 1)) - f x ≤ (L - μ) * pgD h dh x (X i) - L * pgD h dh x (X (i + 1)) := by
    intro i x hx
    have hu := (rel (X i) (run.1 i) (X (i + 1)) (run.1 _)).1
    have hl := (rel (X i) (run.1 i) x hx).2
    have hm := pgThree (z := X i) (L := L) (dh := dh) (run.1 (i + 1)) hx
      (hh _ (run.1 _)) (pgAffine hc.1 (f (X i)) (df (X i)) (X i)) (run.2 i)
    linarith only [hu, hl, hm]
  have mono : Antitone (fun k => f (X k)) := by
    apply antitone_nat_of_succ_le
    intro i
    have hs := step i (X i) (run.1 i)
    rw [show pgD h dh (X i) (X i) = 0 by simp [pgD]] at hs
    have hp := mul_nonneg hL.le (hn _ (run.1 (i + 1)) _ (run.1 i))
    linarith only [hs, hp]
  refine ⟨mono, ?_⟩
  intro k hk x hx
  have hd := hn _ (run.1 0) x hx
  by_cases hu : μ < L
  · refine ⟨?_, (pgSandwich hμ hu hd hk).2⟩
    let q := 1 + μ / (L - μ)
    have hp := sub_pos.mpr hu
    have hq : 1 ≤ q := le_add_of_nonneg_right (div_nonneg hμ hp.le)
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
    have hs := hk'.trans_le (pgSumLower hq k)
    have hw := pgWeighted hμ hu (fun i => f (X i) - f x) (fun i => pgD h dh x (X i))
      (fun _ _ hij => sub_le_sub (mono hij) (le_refl (f x))) (fun i => step i x hx) k
    have ht := mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hq) k) hp.le)
      (hn _ (run.1 k) x hx)
    rw [pgAsSum hμ hu _ hk, le_div_iff₀ hs, mul_comm]
    exact le_trans (le_add_of_nonneg_right ht) hw
  · have hge := le_of_not_gt hu
    have hzero : (L - μ) * pgD h dh x (X 0) = 0 := by
      have hr₀ := rel (X 0) (run.1 0) x hx
      apply le_antisymm (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hd)
      linarith only [hr₀.1, hr₀.2]
    rw [pgRate, ite_eq_right (hL.trans_le hge).ne', ite_eq_left hge, div_mul_eq_mul_div, hzero, zero_div]
    refine ⟨?_, le_rfl⟩
    have hp := mul_nonneg hL.le (hn _ (run.1 1) x hx)
    have hs := step 0 x hx
    rw [hzero] at hs
    have hm : f (X k) ≤ f (X 1) := mono hk
    linarith only [hm, hs, hp]

-- Algorithm 2 and Theorem 3.2. The index n of daWeight is zero-based,
-- so its value is a_(n+1) in the paper.
noncomputable def daWeight (L μ : ℝ) (n : ℕ) : ℝ :=
  1 / (L - μ) * (L / (L - μ)) ^ n

noncomputable def daPsi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f h : E → ℝ) (df dh : E → E →L[ℝ] ℝ) (L μ : ℝ) (X : ℕ → E)
    (k : ℕ) (w : E) : ℝ :=
  h w + ∑ i ∈ Finset.range k, daWeight L μ i *
    (f (X i) + df (X i) (w - X i) + μ * pgD h dh w (X i))

def daRun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (f h : E → ℝ) (df dh : E → E →L[ℝ] ℝ)
    (L μ : ℝ) (X : ℕ → E) : Prop :=
  (∀ i, X i ∈ Q) ∧ h (X 0) = 0 ∧
  ∀ k, ∀ w ∈ Q, daPsi f h df dh L μ X k (X k) ≤ daPsi f h df dh L μ X k w

theorem daPsiSucc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f h : E → ℝ) (df dh : E → E →L[ℝ] ℝ) (L μ : ℝ) (X : ℕ → E)
    (k : ℕ) (w : E) :
    daPsi f h df dh L μ X (k + 1) w = daPsi f h df dh L μ X k w +
      daWeight L μ k * (f (X k) + df (X k) (w - X k) + μ * pgD h dh w (X k)) := by
  unfold daPsi
  rw [Finset.sum_range_succ]
  exact (add_assoc _ _ _).symm

theorem daRatio {L μ : ℝ} (hu : μ < L) :
    L / (L - μ) = 1 + μ / (L - μ) := by
  have hp := sub_pos.mpr hu
  field_simp
  ring

theorem daWeightEq {L μ : ℝ} (hu : μ < L) (k : ℕ) :
    daWeight L μ k * (L - μ) = (1 + μ / (L - μ)) ^ k := by
  rw [daWeight, daRatio hu, mul_comm, ← mul_assoc, mul_one_div_cancel (sub_pos.mpr hu).ne',
    one_mul]

-- Exact affine-plus-Bregman representation at an arbitrary base point.
theorem daModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f h : E → ℝ) (df dh : E → E →L[ℝ] ℝ) {L μ : ℝ} (hu : μ < L) (X : ℕ → E)
    (k : ℕ) (y : E) :
    ∃ g : E →L[ℝ] ℝ, ∀ w,
      daPsi f h df dh L μ X k w = daPsi f h df dh L μ X k y +
        g (w - y) + (1 + μ / (L - μ)) ^ k * pgD h dh w y := by
  induction k with
  | zero =>
    refine ⟨dh y, ?_⟩
    intro w
    simp only [daPsi, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, one_mul, pgD]
    ring
  | succ i ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g + daWeight L μ i • (df (X i) + μ • (dh y - dh (X i))), ?_⟩
    intro w
    have hp : (1 + μ / (L - μ)) ^ (i + 1) =
        (1 + μ / (L - μ)) ^ i + daWeight L μ i * μ := by
      rw [pow_succ, mul_add, mul_one, daWeight, daRatio hu]
      ring
    rw [daPsiSucc, daPsiSucc, hg w, hp]
    simp only [pgD, add_apply, smul_apply,
      sub_apply, smul_eq_mul, map_sub]
    ring

theorem daGrowth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f h : E → ℝ} {df dh : E → E →L[ℝ] ℝ} {L μ : ℝ} {X : ℕ → E}
    (hc : Convex ℝ Q) (hh : ∀ x ∈ Q, HasFDerivWithinAt h (dh x) Q x)
    (hu : μ < L) (run : daRun Q f h df dh L μ X) (k : ℕ) (w : E) (hw : w ∈ Q) :
    daPsi f h df dh L μ X k (X k) + (1 + μ / (L - μ)) ^ k * pgD h dh w (X k) ≤
      daPsi f h df dh L μ X k w := by
  obtain ⟨g, hg⟩ := daModel f h df dh hu X k (X k)
  let φ := fun x => daPsi f h df dh L μ X k (X k) + g (x - X k)
  have hm : ∀ x ∈ Q, φ (X k) + (1 + μ / (L - μ)) ^ k * pgD h dh (X k) (X k) ≤
      φ x + (1 + μ / (L - μ)) ^ k * pgD h dh x (X k) := by
    intro x hx
    exact (hg (X k)).symm.le.trans ((run.2.2 k x hx).trans (hg x).le)
  have hs := pgThree (z := X k) (dh := dh) (run.1 k) hw (hh _ (run.1 _))
    (pgAffine hc (daPsi f h df dh L μ X k (X k)) g (X k)) hm
  exact (add_le_add (hg (X k)).le (le_refl _)).trans (hs.trans (hg w).ge)

theorem daStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f h : E → ℝ} {df dh : E → E →L[ℝ] ℝ} {L μ : ℝ} {X : ℕ → E}
    (hc : Convex ℝ Q) (hh : ∀ x ∈ Q, HasFDerivWithinAt h (dh x) Q x)
    (hμ : 0 ≤ μ) (hu : μ < L) (rel : pgRelative Q f h df dh L μ)
    (run : daRun Q f h df dh L μ X) (k : ℕ) (x : E) (hx : x ∈ Q) :
    let ψ := daPsi f h df dh L μ X
    ψ (k + 1) x - ψ (k + 1) (X (k + 1)) + daWeight L μ k * (f (X (k + 1)) - f x) ≤
      ψ k x - ψ k (X k) := by
  have hp := sub_pos.mpr hu
  have hw : 0 ≤ daWeight L μ k :=
    mul_nonneg (div_nonneg zero_le_one hp.le) (pow_nonneg (div_nonneg (hμ.trans hu.le) hp.le) k)
  have hg := daGrowth hc hh hu run k (X (k + 1)) (run.1 _)
  rw [← daWeightEq hu] at hg
  have h₁ := mul_le_mul_of_nonneg_left (rel _ (run.1 k) _ (run.1 (k + 1))).1 hw
  have h₂ := mul_le_mul_of_nonneg_left (rel _ (run.1 k) x hx).2 hw
  dsimp only
  rw [daPsiSucc, daPsiSucc]
  linarith only [hg, h₁, h₂]

-- A witness for the actual minimum is chosen before quantifying over comparators.
-- [REPAIR] As in claim_1, the covector proof works for finite-dimensional
-- normed spaces, any convex Q, and without separately assuming convexity of f.
def claim_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (f h : E → ℝ) (df dh : E → E →L[ℝ] ℝ) (L μ : ℝ) (X : ℕ → E),
    0 ≤ μ → μ < L → ConvexOn ℝ Q h →
    (∀ x ∈ Q, HasFDerivWithinAt f (df x) Q x) →
    (∀ x ∈ Q, HasFDerivWithinAt h (dh x) Q x) →
    pgRelative (intrinsicInterior ℝ Q) f h df dh L μ →
    daRun Q f h df dh L μ X →
    ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → f (X j) ≤ f (X i)) ∧
      ∀ x ∈ Q, f (X j) - f x ≤ pgRate L μ (h x) k ∧
        pgRate L μ (h x) k ≤ (L - μ) / k * h x

theorem prove_claim_2 : claim_2 := by
  intro E _ _ _ Q f h df dh L μ X hμ hu hc hf hh hr run k hk
  have rel := pgExtend hc.1 hf hh hr
  obtain ⟨j, hj, best⟩ := Finset.exists_min_image (Finset.range k) (fun i => f (X (i + 1)))
    ⟨0, Finset.mem_range.mpr hk⟩
  refine ⟨j + 1, Nat.succ_pos _, Finset.mem_range.mp hj, ?_, ?_⟩
  · intro i hi hik
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ n => exact best n (Finset.mem_range.mpr hik)
  intro x hx
  have hd : 0 ≤ h x := by
    simpa [daPsi, run.2.1] using run.2.2 0 x hx
  refine ⟨?_, (pgSandwich hμ hu hd hk).2⟩
  let q := 1 + μ / (L - μ)
  let ψ := daPsi f h df dh L μ X
  have hp := sub_pos.mpr hu
  have hq : 1 ≤ q := le_add_of_nonneg_right (div_nonneg hμ hp.le)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hs := hk'.trans_le (pgSumLower hq k)
  have acc : ∀ n, n ≤ k →
      pgSum q n * (f (X (j + 1)) - f x) + (L - μ) * (ψ n x - ψ n (X n)) ≤ (L - μ) * h x := by
    intro n
    induction n with
    | zero => simp [pgSum, ψ, daPsi, run.2.1]
    | succ i ih =>
      intro hi
      have hi' := ih (Nat.le_of_succ_le hi)
      have hn : 0 ≤ q ^ i := pow_nonneg (zero_le_one.trans hq) i
      have hb := mul_le_mul_of_nonneg_left (best i (Finset.mem_range.mpr hi)) hn
      have he : (L - μ) * daWeight L μ i = q ^ i :=
        (mul_comm _ _).trans (daWeightEq hu i)
      have ht := mul_le_mul_of_nonneg_left (daStep hc.1 hh hμ hu rel run i x hx) hp.le
      rw [mul_add, ← mul_assoc (L - μ) (daWeight L μ i), he] at ht
      rw [show pgSum q (i + 1) = pgSum q i + q ^ i by
        unfold pgSum
        rw [Finset.sum_range_succ]]
      unfold ψ at *
      linarith only [hi', hb, ht]
  have ht := mul_nonneg hp.le (sub_nonneg.mpr (run.2.2 k x hx))
  rw [pgAsSum hμ hu _ hk, le_div_iff₀ hs, mul_comm]
  exact le_trans (le_add_of_nonneg_right ht) (acc k le_rfl)

end Audit.A11173
