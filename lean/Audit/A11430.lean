import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11430

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

-- Geometry and stochastic model.
variable {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω]

-- Lines 750 and 1175. The center need not be an action.
noncomputable def ogdRadius (X : Set E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ u : E, X ⊆ Metric.ball u r}

theorem ogd_diameter {X : Set E} (hk : IsCompact X) {x z : E} (hx : x ∈ X) (hz : z ∈ X) :
    ‖x - z‖ ≤ 2 * ogdRadius X := by
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨R, hR, hball⟩ := hk.isBounded.subset_ball_lt 0 (0 : E)
  unfold ogdRadius
  refine le_csInf ⟨R, hR, 0, hball⟩ ?_
  rintro r ⟨_, u, hu⟩
  have hxu := Metric.mem_ball.mp (hu hx)
  have hzu := Metric.mem_ball.mp (hu hz)
  rw [← dist_eq_norm]
  linarith [dist_triangle_right x z u]

-- [REPAIR] Equivalent coordinates, lines 483, 519–527. Epoch t represents printed t+1.
noncomputable def ogdChange (X : Set E) (f : ℕ → E → ℝ) (t : ℕ) : ℝ :=
  sSup ((fun x => |f (t+1) x - f t x|) '' X)

noncomputable def ogdClass (X : Set E) (F : Set (ℕ → E → ℝ)) (T : ℕ) (V : ℝ) :
    Set (ℕ → E → ℝ) :=
  {f ∈ F | (∑ t ∈ Finset.range (T-1), ogdChange X f t) ≤ V}

variable [InnerProductSpace ℝ E]

-- Lines 483–496. Only restrictions to X matter, including at the boundary.
structure OgdCosts [FiniteDimensional ℝ E] (X : Set E) (T : ℕ) (G ν : ℝ)
    (f : ℕ → E → ℝ) (z : ℕ → E) (g : ℕ → E → E) : Prop where
  convex : ∀ t < T, ConvexOn ℝ X (f t)
  bound : ∀ t < T, ∀ x ∈ X, |f t x| ≤ G
  gradient : ∀ t < T, ∀ x ∈ X, HasGradientWithinAt (f t) (g t x) X x
  gradBound : ∀ t < T, ∀ x ∈ X, ‖g t x‖ ≤ G
  feasible : ∀ t < T, z t ∈ X
  interior : ∀ t < T, Metric.closedBall (z t) ν ⊆ X
  minimum : ∀ t < T, ∀ x ∈ X, f t (z t) ≤ f t x

-- [REPAIR] Equivalent formulation of lines 499–501. Test conditional expectations against all Borel functions bounded on X. The moment bound M is for the signal itself.
structure OgdFeedback [MeasurableSpace E] (X : Set E) (μ : Measure Ω) (M : ℝ)
    (g : E → E) (a b : Ω → E) : Prop where
  observed : Measurable b
  mean : ∀ q : E → E, Measurable q → (∃ K : ℝ, ∀ x ∈ X, ‖q x‖ ≤ K) →
    Integrable (fun ω => ⟪b ω, q (a ω)⟫_ℝ) μ ∧
    Integrable (fun ω => ⟪g (a ω), q (a ω)⟫_ℝ) μ ∧
    (∫ ω, ⟪b ω, q (a ω)⟫_ℝ ∂μ) = ∫ ω, ⟪g (a ω), q (a ω)⟫_ℝ ∂μ
  square : Integrable (fun ω => ‖b ω‖ ^ 2) μ
  moment : ∀ q : E → ℝ, Measurable q → (∀ x ∈ X, 0 ≤ q x ∧ q x ≤ 1) →
    (∫ ω, q (a ω) * ‖b ω‖ ^ 2 ∂μ) ≤ M * ∫ ω, q (a ω) ∂μ

-- Lines 620–628, 731–749 and 764. A projected update is made exactly when
-- the following action belongs to the same batch. Batch starts are specified below.
structure OgdRun [MeasurableSpace E] (X : Set E) (μ : Measure Ω) (T B : ℕ) (η M : ℝ)
    (f : ℕ → E → ℝ) (g : ℕ → E → E) (a b : ℕ → Ω → E) : Prop where
  prob : IsProbabilityMeasure μ
  action : ∀ t < T, Measurable (a t)
  feasible : ∀ t < T, ∀ᵐ ω ∂μ, a t ω ∈ X
  cost : ∀ t < T, AEStronglyMeasurable (fun ω => f t (a t ω)) μ
  feedback : ∀ t < T, OgdFeedback X μ M (g t) (a t) (b t)
  project : ∀ t, t + 1 < T → (t+1) % B ≠ 0 → ∀ᵐ ω ∂μ, ∀ u ∈ X,
    ‖a (t+1) ω - (a t ω - η • b t ω)‖ ≤ ‖u - (a t ω - η • b t ω)‖

-- [REPAIR] Safe generalization of lines 505–514, 597, 622–627 and 764. All past feedback allows carrying the last iterate. Reading entries 1 through B−1 recovers the shorter history of lines 597 and 626.
-- The common seed law is fixed. The past is zero-padded, most recent first.
def OgdStarts [MeasurableSpace E] (S : Set (ℕ → E → ℝ)) (T B : ℕ)
    (μ : (ℕ → E → ℝ) → Measure Ω) (a b : (ℕ → E → ℝ) → ℕ → Ω → E) : Prop :=
  ∃ (U : Type) (_ : MeasurableSpace U) (law : Measure U)
    (seed : (ℕ → E → ℝ) → Ω → U) (init : ℕ → U × (ℕ → E) → E),
    (∀ t, Measurable (init t)) ∧ ∀ f ∈ S, Measurable (seed f) ∧
    Measure.map (seed f) (μ f) = law ∧
    ∀ t < T, t % B = 0 → ∀ᵐ ω ∂μ f,
      a f t ω = init t (seed f ω, fun i =>
        if i < t then b f (t - 1 - i) ω else 0)

noncomputable def ogdExcess (T : ℕ) (μ : Measure Ω)
    (f : ℕ → E → ℝ) (z : ℕ → E) (a : ℕ → Ω → E) : ℝ :=
  (∫ ω, ∑ t ∈ Finset.range T, f t (a t ω) ∂μ) - ∑ t ∈ Finset.range T, f t (z t)

-- [REPAIR] Implicit convention, lines 525–541. The real supremum of an empty uncertainty class is zero here. For a nonempty class the proved bound gives boundedness.
noncomputable def ogdRegret (S : Set (ℕ → E → ℝ)) (T : ℕ)
    (μ : (ℕ → E → ℝ) → Measure Ω) (z : (ℕ → E → ℝ) → ℕ → E)
    (a : (ℕ → E → ℝ) → ℕ → Ω → E) : ℝ :=
  sSup ((fun f => ogdExcess T (μ f) f (z f) (a f)) '' S)


noncomputable def ogdB (T : ℕ) (V : ℝ) : ℕ :=
  ⌈((T : ℝ) / V) ^ ((2 : ℝ) / 3)⌉₊

noncomputable def ogdEta (r G : ℝ) (B : ℕ) : ℝ :=
  r / (G * Real.sqrt B)

theorem ogd_rate {t V : ℝ} (ht : 0 < t) (hv : 0 < V) :
    let d := (t / V) ^ ((2 : ℝ) / 3)
    V * d = V ^ ((1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) ∧
    V * d * Real.sqrt d = t := by
  dsimp only
  constructor
  · rw [Real.div_rpow ht.le hv.le, ← mul_div_assoc, div_eq_iff (by positivity)]
    calc
      _ = (V ^ ((1 : ℝ) / 3) * V ^ ((2 : ℝ) / 3)) * t ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hv]
        norm_num
      _ = _ := by ring
  · have h := div_pos ht hv
    rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_mul h.le, ← Real.rpow_add h,
      show (2 : ℝ) / 3 + 2 / 3 * (1 / 2) = 1 by norm_num, Real.rpow_one,
      mul_div_cancel₀ _ hv.ne']

theorem ogd_scale {r G M t b s : ℝ} (hr : 0 < r) (hG : 0 < G)
    (ht : 0 < t) (hb : 0 < b) (hbt : b ≤ t) (hs : 1 ≤ s) (hsq : s ^ 2 = b) :
    let η := r / (G * s)
    (t / b + 1) * ((2*r)^2 / (2*η) + 2*G) + t * (η*M / 2) ≤
      (2 * (2*r*G + 2*G) + r/G*M/2) * (t / s) := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have h1 : t / b + 1 ≤ 2 * (t / b) := by
    linarith only [(one_le_div hb).mpr hbt]
  have h2 : (2*r)^2 / (2*(r / (G*s))) + 2*G ≤ (2*r*G + 2*G)*s := by
    have he : (2*r)^2 / (2*(r / (G*s))) = 2*r*G*s := by
      field_simp
    rw [he, add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs)
  dsimp only
  calc
    _ ≤ 2 * (t / b) * ((2*r*G + 2*G)*s) + t * (r / (G*s)*M / 2) :=
      add_le_add (mul_le_mul h1 h2 (by positivity) (by positivity)) le_rfl
    _ = _ := by
      rw [← hsq]
      field_simp

theorem ogd_numeric {r G M : ℝ} (hr : 0 < r) (hG : 0 < G) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ) (V : ℝ), 2 ≤ T → 1 ≤ V → V ≤ T →
      let B := ogdB T V
      let η := ogdEta r G B
      0 < B ∧ 0 < η ∧
      ((T : ℝ) / B + 1) * ((2*r)^2 / (2*η) + 2*G) + T * (η*M / 2) + 2 * B * V ≤
        C * V ^ ((1 : ℝ)/3) * (T : ℝ)^((2 : ℝ)/3) := by
  let A := 2 * (2*r*G + 2*G) + r/G*M/2
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A + 4, by positivity, ?_⟩
  intro T V hT hv hvt
  let d := ((T : ℝ) / V) ^ ((2 : ℝ) / 3)
  let B := ogdB T V
  have ht : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hv' : 0 < V := zero_lt_one.trans_le hv
  have hratio := (one_le_div hv').mpr hvt
  have hd : 1 ≤ d := Real.one_le_rpow hratio (by norm_num)
  have hd' := zero_lt_one.trans_le hd
  have hB : 0 < B := Nat.ceil_pos.mpr hd'
  have hdb : d ≤ B := Nat.le_ceil d
  have hb : 0 < (B : ℝ) := hd'.trans_le hdb
  have hbt : B ≤ T := Nat.ceil_le.mpr
    ((Real.rpow_le_self_of_one_le hratio (by norm_num)).trans (div_le_self ht.le hv))
  have hub : (B : ℝ) ≤ 2 * d := by
    have h : (B : ℝ) < d + 1 := Nat.ceil_lt_add_one hd'.le
    linarith only [hd, h]
  have hs := Real.one_le_sqrt.mpr (hd.trans hdb)
  obtain ⟨hpow, hid⟩ := ogd_rate ht hv'
  have hrate : (T : ℝ) / Real.sqrt B ≤ V * d :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
      (hid.symm.le.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hdb) (mul_pos hv' hd').le))
  refine ⟨hB, div_pos hr (mul_pos hG (Real.sqrt_pos.mpr hb)), ?_⟩
  calc
    _ ≤ A * (V * d) + 2 * (2 * d) * V :=
      add_le_add ((ogd_scale (M := M) hr hG ht hb (by exact_mod_cast hbt) hs
        (Real.sq_sqrt hb.le)).trans (mul_le_mul_of_nonneg_left hrate hA))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub (by norm_num)) hv'.le)
    _ = (A + 4) * (V * d) := by ring
    _ = _ := by rw [hpow, mul_assoc]

open scoped InnerProductSpace RealInnerProductSpace

theorem ogd_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {x y z g : E} {η : ℝ}
    (hc : Convex ℝ X) (hy : y ∈ X) (hz : z ∈ X) (hη : 0 < η)
    (hproj : ∀ u ∈ X, ‖y - (x - η • g)‖ ≤ ‖u - (x - η • g)‖) :
    ⟪g, x - z⟫_ℝ ≤ ‖x - z‖ ^ 2 / (2 * η) - ‖y - z‖ ^ 2 / (2 * η) +
      (η / 2) * ‖g‖ ^ 2 := by
  let p := x - η • g
  have hmin : ‖p - y‖ = ⨅ u : X, ‖p - u‖ := by
    let : Nonempty X := ⟨⟨y, hy⟩⟩
    symm
    apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    · intro u
      rw [norm_sub_rev p y, norm_sub_rev p (u : E)]
      exact hproj u u.property
    · exact fun _ ht => ⟨⟨y, hy⟩, ht⟩
  have hang := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hmin z hz
  have hdist : ‖y - z‖ ^ 2 ≤ ‖p - z‖ ^ 2 := by
    rw [norm_sub_rev y z, ← sub_sub_sub_cancel_right p z y,
      norm_sub_sq_real (p - y) (z - y)]
    linarith only [hang, sq_nonneg ‖p - y‖]
  rw [show p - z = x - z - η • g from sub_right_comm x (η • g) z,
    norm_sub_sq_real (x - z) (η • g), real_inner_smul_right, real_inner_comm g (x - z),
    norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hdist
  field_simp
  linarith only [hdist]

theorem ogd_convex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : Set E} {f : E → ℝ} {x z g : E} (hc : ConvexOn ℝ X f)
    (hx : x ∈ X) (hz : z ∈ X) (hg : HasGradientWithinAt f g X x) :
    f x - f z ≤ ⟪g, x - z⟫_ℝ := by
  have hm := hc.1.mapsTo_lineMap hx hz
  have hline : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (f ∘ AffineMap.lineMap x z) :=
    (hc.comp_affineMap (AffineMap.lineMap x z)).subset hm (convex_Icc _ _)
  have hd : HasDerivWithinAt (f ∘ AffineMap.lineMap x z) ⟪g, z - x⟫_ℝ
      (Set.Icc (0 : ℝ) 1) 0 :=
    hg.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0
      AffineMap.hasDerivWithinAt_lineMap hm (by simp)
  have hs := hline.le_slope_of_hasDerivWithinAt (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hd
  simp [slope_def_field, inner_sub_right] at hs
  rw [inner_sub_right]
  linarith only [hs]

theorem ogd_batch_sum {T B : ℕ} {V D A L : ℝ} (r v P : ℕ → ℝ)
    (hT : 0 < T) (hB : 0 < B) (hD : 0 ≤ D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (htv : (∑ t ∈ Finset.range (T - 1), v t) ≤ V) (h0 : P 0 ≤ D)
    (hs : ∀ t, t + 1 < T → r t ≤ P t - P (t + 1) + A + 2 * B * v t)
    (he : ∀ t, t < T → r t ≤ P t + (↑(t / B) : ℝ) * (D + L) + L) :
    (∑ t ∈ Finset.range T, r t) ≤ ((T : ℝ) / B + 1) * (D + L) + T * A + 2 * B * V := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hd : (↑(n / B) : ℝ) ≤ (↑n.succ : ℝ) / B := by
    apply (le_div_iff₀ hb).2
    exact_mod_cast (Nat.div_mul_le_self n B).trans (Nat.le_succ n)
  have hq := mul_le_mul_of_nonneg_right hd (add_nonneg hD hL)
  have hj := mul_le_mul_of_nonneg_left htv (mul_nonneg zero_le_two hb.le)
  have hr := Finset.sum_le_sum (s := Finset.range n)
    (fun t ht => hs t (Nat.succ_lt_succ (Finset.mem_range.mp ht)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub',
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hr
  rw [Finset.sum_range_succ, Nat.cast_succ]
  rw [Nat.cast_succ] at hq
  change 2 * (B : ℝ) * (∑ t ∈ Finset.range n, v t) ≤ 2 * B * V at hj
  linarith only [hr, h0, he n (Nat.lt_succ_self n), hq, hj, hA]

theorem ogd_batch_weight {w u b x y v : ℝ} (hu : u = w - 1) (hu0 : 1 ≤ u)
    (hub : u ≤ b) (hv : 0 ≤ v) (hy : y ≤ x + 2 * v) :
    u * y + x ≤ w * x + 2 * b * v := by
  have h₁ := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hu0)
  have h₂ := mul_le_mul_of_nonneg_right hub hv
  rw [hu] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

theorem ogd_batch {T B : ℕ} {V D A L : ℝ} (c : ℕ → ℕ → ℝ) (loss v : ℕ → ℝ)
    (p : ℕ → ℕ → ℝ) (hT : 0 < T) (hB : 0 < B) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hv : ∀ t, t + 1 < T → 0 ≤ v t)
    (htv : (∑ t ∈ Finset.range (T - 1), v t) ≤ V)
    (hdiff : ∀ t, t + 1 < T → ∀ s, s < T → |c (t+1) s - c t s| ≤ v t)
    (hmin : ∀ t, t < T → ∀ s, s < T → c t t ≤ c t s)
    (hp : ∀ t, t < T → ∀ s, s < T → 0 ≤ p t s ∧ p t s ≤ D)
    (hlast : ∀ t, t < T → ∀ s, s < T → loss t - c t s ≤ L)
    (hstep : ∀ t, t+1 < T → (t+1) % B ≠ 0 → ∀ s, s < T →
      loss t - c t s ≤ p t s - p (t+1) s + A) :
    (∑ t ∈ Finset.range T, loss t) - (∑ t ∈ Finset.range T, c t t) ≤
      ((T : ℝ) / B + 1) * (D + L) + T * A + 2 * B * V := by
  -- Use the first minimizer in each batch and charge its gap to the remaining rounds.
  let s (t : ℕ) := B * (t / B)
  let w (t : ℕ) := (B : ℝ) - ↑(t % B)
  let g (t : ℕ) := c t (s t) - c t t
  let P (t : ℕ) := p t (s t) + w t * g t - (↑(t / B) : ℝ) * (D + L)
  have hs (t : ℕ) (ht : t < T) : s t < T :=
    lt_of_le_of_lt (Nat.mul_div_le t B) ht
  have hw (t : ℕ) : 1 ≤ w t := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show 1 + t % B ≤ B from by
      rw [Nat.add_comm]
      exact Nat.mod_lt t hB)
  have hfinal (t : ℕ) (ht : t < T) :
      loss t - c t t ≤ P t + (↑(t / B) : ℝ) * (D + L) + L := by
    have hg : g t ≤ w t * g t :=
      le_mul_of_one_le_left (sub_nonneg.mpr (hmin t ht (s t) (hs t ht))) (hw t)
    dsimp only [P, g] at hg ⊢
    linarith only [hg, (hp t ht (s t) (hs t ht)).1, hlast t ht (s t) (hs t ht)]
  rw [← Finset.sum_sub_distrib]
  refine ogd_batch_sum (fun t => loss t - c t t) v P hT hB hD hA hL htv ?_ ?_ hfinal
  · simpa [P, g, s] using (hp 0 hT 0 hT).2
  intro t ht
  have ht' : t < T := Nat.lt_of_succ_lt ht
  by_cases h : (t + 1) % B = 0
  · have he : s (t + 1) = t + 1 := by
      simpa only [h, Nat.zero_add] using Nat.mod_add_div (t + 1) B
    have hg : g (t + 1) = 0 := by simp only [g, he, sub_self]
    have hj := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) B)) (hv t ht)
    have hP : P (t + 1) ≤ D - ((↑(t / B) : ℝ) + 1) * (D + L) := by
      dsimp only [P]
      rw [hg, mul_zero, add_zero, Nat.succ_div_of_mod_eq_zero h, Nat.cast_add, Nat.cast_one]
      exact sub_le_sub (hp (t + 1) ht (s (t + 1)) (hs (t + 1) ht)).2 le_rfl
    linarith only [hfinal t ht', hP, hj, hA]
  · have hd := Nat.succ_div_of_mod_ne_zero h
    have he : s (t + 1) = s t := by simp only [s, hd]
    have hm : (t + 1) % B = t % B + 1 := by
      have h₁ := Nat.mod_add_div (t + 1) B
      rw [hd] at h₁
      have h₂ := Nat.mod_add_div t B
      omega
    have hu : w (t + 1) = w t - 1 := by
      simp only [w, hm, Nat.cast_add, Nat.cast_one, sub_sub]
    have hb : w (t + 1) ≤ B := sub_le_self _ (Nat.cast_nonneg _)
    have hg : g (t + 1) ≤ g t + 2 * v t := by
      dsimp only [g]
      rw [he]
      linarith only [(abs_le.mp (hdiff t ht (s t) (hs t ht'))).2,
        (abs_le.mp (hdiff t ht (t + 1) ht)).1, hmin t ht' (t + 1) ht]
    have ha := ogd_batch_weight hu (hw (t + 1)) hb (hv t ht) hg
    dsimp only [P, g] at ha ⊢
    rw [he, hd]
    rw [he] at ha
    linarith only [ha, hstep t ht h (s t) (hs t ht')]

-- Expected losses, energy and the bound on each trajectory law.
variable [FiniteDimensional ℝ E]
variable {μ : Measure Ω}
variable {X : Set E} {T B : ℕ} {G ν M η V : ℝ}
variable {f : ℕ → E → ℝ} {z : ℕ → E} {g : ℕ → E → E} {a b : ℕ → Ω → E}

theorem ogd_change_le (hf : OgdCosts X T G ν f z g) {t : ℕ} (ht : t+1 < T)
    {x : E} (hx : x ∈ X) : |f (t+1) x - f t x| ≤ ogdChange X f t := by
  apply le_csSup _ (Set.mem_image_of_mem _ hx)
  refine ⟨2 * G, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (abs_sub _ _).trans ((add_le_add (hf.bound _ ht u hu)
    (hf.bound _ (Nat.lt_of_succ_lt ht) u hu)).trans (two_mul G).symm.le)

variable [MeasurableSpace E]

theorem ogd_loss_int (hf : OgdCosts X T G ν f z g) (ha : OgdRun X μ T B η M f g a b)
    {t : ℕ} (ht : t < T) : Integrable (fun ω => f t (a t ω)) μ := by
  let := ha.prob
  refine Integrable.of_bound (ha.cost t ht) G ?_
  filter_upwards [ha.feasible t ht] with ω hω
  exact (Real.norm_eq_abs _).le.trans (hf.bound t ht _ hω)

theorem ogd_loss_le (hf : OgdCosts X T G ν f z g) (ha : OgdRun X μ T B η M f g a b)
    {t : ℕ} (ht : t < T) {u : E} (hu : u ∈ X) :
    (∫ ω, f t (a t ω) ∂μ) - f t u ≤ 2 * G := by
  let := ha.prob
  have hub : (∫ ω, f t (a t ω) ∂μ) ≤ ∫ _ : Ω, G ∂μ := by
    refine integral_mono_ae (ogd_loss_int hf ha ht) (integrable_const _) ?_
    filter_upwards [ha.feasible t ht] with ω hω
    exact (abs_le.mp (hf.bound t ht _ hω)).2
  simp only [integral_const, probReal_univ, one_smul] at hub
  linarith only [hub, (abs_le.mp (hf.bound t ht u hu)).1]

theorem ogd_total (hf : OgdCosts X T G ν f z g) (ha : OgdRun X μ T B η M f g a b) :
    ogdExcess T μ f z a = (∑ t ∈ Finset.range T, ∫ ω, f t (a t ω) ∂μ) -
      ∑ t ∈ Finset.range T, f t (z t) := by
  unfold ogdExcess
  rw [integral_finsetSum _ (f := fun t ω => f t (a t ω))
    (fun _ ht => ogd_loss_int hf ha (Finset.mem_range.mp ht))]

theorem ogd_trivial (hk : IsCompact X) (hd : ogdRadius X ≤ 0 ∨ G ≤ 0)
    (hf : OgdCosts X T G ν f z g) (ha : OgdRun X μ T B η M f g a b) :
    ogdExcess T μ f z a ≤ 0 := by
  let := ha.prob
  rw [ogd_total hf ha, sub_nonpos]
  apply Finset.sum_le_sum
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have hz := hf.feasible t ht'
  rcases hd with hr | hG
  · apply le_of_eq
    apply integral_eq_const
    filter_upwards [ha.feasible t ht'] with ω hω
    have h : a t ω = z t := sub_eq_zero.mp (norm_le_zero_iff.mp
      ((ogd_diameter hk hω hz).trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two hr)))
    rw [h]
  · exact sub_nonpos.mp ((ogd_loss_le hf ha ht' hz).trans
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two hG))

variable [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem ogd_energy (hk : IsCompact X) (ha : OgdRun X μ T B η M f g a b)
    (hη : 0 < η) {t : ℕ} (ht : t < T) {u : E} (hu : u ∈ X) :
    Integrable (fun ω => ‖a t ω - u‖ ^ 2 / (2 * η)) μ ∧
    0 ≤ (∫ ω, ‖a t ω - u‖ ^ 2 / (2 * η) ∂μ) ∧
    (∫ ω, ‖a t ω - u‖ ^ 2 / (2 * η) ∂μ) ≤ (2 * ogdRadius X)^2 / (2 * η) := by
  let := ha.prob
  have hupp : ∀ᵐ ω ∂μ, ‖a t ω - u‖ ^ 2 / (2 * η) ≤ (2 * ogdRadius X)^2 / (2 * η) := by
    filter_upwards [ha.feasible t ht] with ω hω
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (ogd_diameter hk hω hu) 2) (by positivity)
  have hi : Integrable (fun ω => ‖a t ω - u‖ ^ 2 / (2 * η)) μ := by
    refine Integrable.of_bound ?_ ((2 * ogdRadius X)^2 / (2 * η)) ?_
    · exact ((((ha.action t ht).sub_const u).norm.pow_const 2).div_const _).aestronglyMeasurable
    · filter_upwards [hupp] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖a t ω - u‖ ^ 2 / (2 * η))]
      exact hω
  refine ⟨hi, integral_nonneg (fun _ => by positivity), ?_⟩
  have h := integral_mono_ae hi (integrable_const ((2 * ogdRadius X)^2 / (2 * η))) hupp
  simpa only [integral_const, probReal_univ, one_smul] using h

-- [REPAIR] Proof detail, lines 499–501 and 1175–1195. Account for the second moment M independently of the deterministic gradient bound G.
theorem ogd_expectation (hk : IsCompact X) (hc : Convex ℝ X) (hη : 0 < η)
    (hf : OgdCosts X T G ν f z g) (ha : OgdRun X μ T B η M f g a b)
    {t : ℕ} (ht : t+1 < T) (hm : (t+1) % B ≠ 0) {u : E} (hu : u ∈ X) :
    (∫ ω, f t (a t ω) ∂μ) - f t u ≤
      (∫ ω, ‖a t ω - u‖ ^ 2 / (2 * η) ∂μ) -
      (∫ ω, ‖a (t+1) ω - u‖ ^ 2 / (2 * η) ∂μ) + η * M / 2 := by
  let := ha.prob
  have ht' := Nat.lt_of_succ_lt ht
  have hfb := ha.feedback t ht'
  obtain ⟨hbi, hgi, he⟩ := hfb.mean (fun x => x - u) (measurable_id.sub_const u)
    ⟨2 * ogdRadius X, fun _ hx => ogd_diameter hk hx hu⟩
  have hil := ogd_loss_int hf ha ht'
  have hi := (ogd_energy hk ha hη ht' hu).1
  have hj := (ogd_energy hk ha hη ht hu).1
  have hsq : (∫ ω, ‖b t ω‖ ^ 2 ∂μ) ≤ M := by
    simpa using hfb.moment (fun _ => 1) measurable_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  calc
    _ = ∫ ω, f t (a t ω) - f t u ∂μ := by
      rw [integral_sub hil (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, ⟪g t (a t ω), a t ω - u⟫_ℝ ∂μ := by
      refine integral_mono_ae (hil.sub (integrable_const _)) hgi ?_
      filter_upwards [ha.feasible t ht'] with ω hx
      exact ogd_convex (hf.convex t ht') hx hu (hf.gradient t ht' _ hx)
    _ = ∫ ω, ⟪b t ω, a t ω - u⟫_ℝ ∂μ := he.symm
    _ ≤ ∫ ω, ‖a t ω - u‖ ^ 2 / (2 * η) - ‖a (t+1) ω - u‖ ^ 2 / (2 * η)
          + η / 2 * ‖b t ω‖ ^ 2 ∂μ := by
      refine integral_mono_ae hbi ((hi.sub hj).add (hfb.square.const_mul (η / 2))) ?_
      filter_upwards [ha.feasible _ ht, ha.project t ht hm] with ω hy hp
      exact ogd_projection hc hy hu hη hp
    _ ≤ _ := by
      rw [integral_add (hi.sub' hj) (hfb.square.const_mul (η / 2)),
        integral_sub hi hj, integral_const_mul]
      apply add_le_add le_rfl
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem ogd_one_run (hk : IsCompact X) (hc : Convex ℝ X) (hT : 0 < T)
    (hB : 0 < B) (hη : 0 < η) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hf : OgdCosts X T G ν f z g) (ha : OgdRun X μ T B η M f g a b)
    (hv : (∑ t ∈ Finset.range (T-1), ogdChange X f t) ≤ V) :
    ogdExcess T μ f z a ≤ ((T : ℝ) / B + 1) *
        ((2 * ogdRadius X) ^ 2 / (2 * η) + 2 * G) + T * (η * M / 2) + 2 * B * V := by
  rw [ogd_total hf ha]
  refine ogd_batch (fun t s => f t (z s)) (fun t => ∫ ω, f t (a t ω) ∂μ) (ogdChange X f)
    (fun t s => ∫ ω, ‖a t ω - z s‖ ^ 2 / (2 * η) ∂μ) hT hB
    (by positivity) (by positivity) (by positivity) ?_ hv ?_ ?_ ?_ ?_ ?_
  · exact fun _ ht => (abs_nonneg _).trans (ogd_change_le hf ht (hf.feasible 0 hT))
  · exact fun _ ht _ hs => ogd_change_le hf ht (hf.feasible _ hs)
  · exact fun t ht _ hs => hf.minimum t ht _ (hf.feasible _ hs)
  · exact fun _ ht _ hs => (ogd_energy hk ha hη ht (hf.feasible _ hs)).2
  · exact fun _ ht _ hs => ogd_loss_le hf ha ht (hf.feasible _ hs)
  · exact fun _ ht hm _ hs => ogd_expectation hk hc hη hf ha ht hm (hf.feasible _ hs)


theorem ogd_worst {E Ω : Type} [MeasurableSpace Ω] {S : Set (ℕ → E → ℝ)}
    {T : ℕ} {μ : (ℕ → E → ℝ) → Measure Ω} {z : (ℕ → E → ℝ) → ℕ → E}
    {a : (ℕ → E → ℝ) → ℕ → Ω → E} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ f ∈ S, ogdExcess T (μ f) f (z f) (a f) ≤ R) : ogdRegret S T μ z a ≤ R := by
  unfold ogdRegret
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Set.image_empty, Real.sSup_empty]
    exact hR
  · apply csSup_le (hS.image _)
    rintro _ ⟨f, hf, rfl⟩
    exact h f hf

-- [REPAIR] Equivalent coordinates, lines 483–496 and 519–527. Use finite-dimensional real inner product spaces and zero-based epochs. Only the first T costs are used.
-- [REPAIR] Equivalent formulation, lines 499–501. Conditional means and second moments use bounded Borel tests on X. M is uniform over horizons, budgets, epochs and instances.
-- [REPAIR] Safe generalization, lines 523 and 1175. Quantify over every endpoint 1 ≤ V ≤ T, including the endpoint of every admissible nondecreasing budget sequence.
-- [REPAIR] Safe generalization, lines 505–514, 597, 626 and 764. Measurable starts may use all past feedback, covering both carried iterates and the shorter history of line 626.
-- [REPAIR] Implicit convention, lines 525–541. On an empty uncertainty class the real supremum is zero. No nonemptiness is needed for the bound.
-- [REPAIR] Degenerate case, lines 485–488 and 755. For G = 0 use the totalized quotient, giving step zero. Loss is then identically zero. A zero radius also gives zero regret.
-- [REPAIR] Proof detail, lines 754–759 and 1175–1195. Keep the existential constant, allowing dependence on M. The proof does not assume noisy feedback bounded by G.
-- [REPAIR] Lines 755-757. The same C works uniformly over runs and cost classes with fixed bounds. We also prove 0 ≤ C, harmless since replacing C by max(C,0) only increases the right side.
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (X : Set E) (G ν M : ℝ),
    IsCompact X → Convex ℝ X → X.Nonempty → 0 ≤ G → 0 < ν → 0 ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ) (V : ℝ), 2 ≤ T → 1 ≤ V → V ≤ T →
      let B := ogdB T V
      let η := ogdEta (ogdRadius X) G B
      ∀ (F : Set (ℕ → E → ℝ)) (Ω : Type) [MeasurableSpace Ω]
        (μ : (ℕ → E → ℝ) → Measure Ω) (z : (ℕ → E → ℝ) → ℕ → E)
        (g : (ℕ → E → ℝ) → ℕ → E → E) (a b : (ℕ → E → ℝ) → ℕ → Ω → E),
        let S := ogdClass X F T V
        (∀ f ∈ F, OgdCosts X T G ν f (z f) (g f)) →
        OgdStarts S T B μ a b →
        (∀ f ∈ S, OgdRun X (μ f) T B η M f (g f) (a f) (b f)) →
        ogdRegret S T μ z a ≤ C * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)

theorem prove_claim_1 : claim_1 := by
  intro E _ _ _ _ _ X G ν M hk hc _ hG _ hM
  by_cases h : 0 < ogdRadius X ∧ 0 < G
  · obtain ⟨C, hC, hnum⟩ := ogd_numeric h.1 h.2 hM
    refine ⟨C, hC, ?_⟩
    intro T V hT hv hvt B η F Ω _ μ z g a b S hf _ ha
    obtain ⟨hB, hη, hbound⟩ := hnum T V hT hv hvt
    have hv' : 0 < V := zero_lt_one.trans_le hv
    refine ogd_worst (by positivity) ?_
    intro f hfs
    exact (ogd_one_run hk hc (by omega : 0 < T) hB hη hG hM
      (hf f hfs.1) (ha f hfs) hfs.2).trans hbound
  · have hd : ogdRadius X ≤ 0 ∨ G ≤ 0 := by
      by_cases hr : 0 < ogdRadius X
      · exact Or.inr (le_of_not_gt (fun hg => h ⟨hr, hg⟩))
      · exact Or.inl (le_of_not_gt hr)
    refine ⟨0, le_rfl, ?_⟩
    intro T V _ _ _ B η F Ω _ μ z g a b S hf _ ha
    rw [zero_mul, zero_mul]
    refine ogd_worst le_rfl ?_
    intro f hfs
    exact ogd_trivial hk hd (hf f hfs.1) (ha f hfs)

end Audit.A11430
