import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11463

open MeasureTheory Set

abbrev Cov (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

noncomputable def divg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) (q : E → Cov E) (x y : E) := p x - p y - q y (x - y)

noncomputable def eta (a R B : ℝ) (i : ℕ) : ℝ := a * R / (2 * B * Real.sqrt (i + 1 : ℝ))

noncomputable def delta (u B H : ℝ) (i : ℕ) : ℝ := u * B / H / (i + 1 : ℝ)

def AvgLe {T : Type} [MeasurableSpace T] (m : Measure T) (q : T → ℝ) (Q : ℝ) :=
  Integrable q m ∧ (∫ w, q w ∂m) ≤ Q

def RMS {T : Type} [MeasurableSpace T] (m : Measure T) (k : T → ℝ) (K : ℝ) :=
  AEStronglyMeasurable k m ∧ Integrable (fun w => k w ^ 2) m ∧
    (∫ w, k w ^ 2 ∂m) = K ^ 2

lemma rmsMean {T : Type} [MeasurableSpace T] {m : Measure T} [IsProbabilityMeasure m]
    {k : T → ℝ} {K : ℝ} (hk : RMS m k K) (hp : 0 < K) :
    AvgLe m k K := by
  obtain ⟨hm, hi, he⟩ := hk
  have h : Integrable k m := (hi.add (integrable_const (1 : ℝ))).mono' hm
    (ae_of_all _ fun w => by
      change ‖k w‖ ≤ k w ^ 2 + 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (k w + 1), sq_nonneg (k w - 1)])
  refine ⟨h, ?_⟩
  have ht := integral_mono (h.const_mul (2 * K)) (hi.add (integrable_const (K ^ 2)))
    (fun w => show 2 * K * k w ≤ k w ^ 2 + K ^ 2 by nlinarith [sq_nonneg (k w - K)])
  rw [integral_const_mul, integral_add' hi (integrable_const _), he] at ht
  simp only [integral_const, probReal_univ, one_smul] at ht
  apply le_of_mul_le_mul_left _ hp
  linarith

lemma takeMean {T : Type} [MeasurableSpace T] {m : Measure T} [IsProbabilityMeasure m]
    {f q k h : T → ℝ} {a d e b c t Q K : ℝ}
    (ha : 0 < a) (he : 0 ≤ e) (hb : 0 ≤ b) (_hc : 0 ≤ c) (ht : 0 ≤ t)
    (hQ : AvgLe m q Q) (hK : RMS m k K) (hp : 0 < K) (hh : Integrable h m)
    (hf : ∀ w, 0 ≤ f w)
    (hw : ∀ᵐ w ∂m, f w / a ≤ d / a + e * (b * q w + c * k w ^ 2) + t * k w - h w) :
    (∫ w, f w ∂m) / a ≤ d / a + e * (b * Q + c * K ^ 2) + t * K - ∫ w, h w ∂m := by
  obtain ⟨hi, hs⟩ := rmsMean hK hp
  have h₁ := hQ.1.const_mul b
  have h₂ := hK.2.1.const_mul c
  have h₃ := (h₁.add h₂).const_mul e
  have h₄ := (integrable_const (d / a) (μ := m)).add h₃
  have h₅ := hi.const_mul t
  have hm := integral_mono_of_nonneg
    (ae_of_all m fun w => div_nonneg (hf w) ha.le) ((h₄.add h₅).sub hh) hw
  rw [integral_div, integral_sub' (h₄.add h₅) hh, integral_add' h₄ h₅,
    integral_add' (integrable_const _) h₃, integral_const_mul, integral_add' h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul, hK.2.2] at hm
  simp only [integral_const, probReal_univ, one_smul] at hm
  exact hm.trans (sub_le_sub (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hQ.2 hb) le_rfl) he))
    (mul_le_mul_of_nonneg_left hs ht)) le_rfl)

lemma boundedProb {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
    {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ w, f w ∈ Set.Icc 0 M) : Integrable f m := by
  apply Integrable.of_bound hf.aestronglyMeasurable M
  exact Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb w).1]
    exact (hb w).2

lemma freshLaw {Ω E A C : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    [MeasurableSpace C]
    {m : Measure Ω} {P : Measure A} {μ : Measure E}
    [IsProbabilityMeasure m] [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {x : Ω → C} {s : Ω → A} {z : Ω → E} {K : C × A × E → ℝ} {d : Ω → ℝ}
    (hx : Measurable x)
    (hp : MeasurePreserving (fun w => (x w, s w, z w)) m ((m.map x).prod (P.prod μ)))
    (hK : Integrable K ((m.map x).prod (P.prod μ))) (hd : Integrable d m)
    (hle : ∀ᵐ w ∂m, d w ≤ K (x w, s w, z w)) :
    (∫ w, d w ∂m) ≤ ∫ w, ∫ t, ∫ v, K (x w, t, v) ∂μ ∂P ∂m := by
  refine (integral_mono_ae hd (hp.integrable_comp_of_integrable hK) hle).trans_eq ?_
  have hk := hK.aestronglyMeasurable
  rw [← hp.map_eq] at hk
  rw [Function.comp_def, ← integral_map hp.measurable.aemeasurable hk,
    hp.map_eq, integral_prod K hK, integral_map hx.aemeasurable hK.integral_prod_left.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_map hx.aemeasurable hK.prod_right_ae] with w hw
  exact integral_prod (fun b => K (x w, b)) hw

lemma scalarIncrements (x : ℝ) (hx : 0 ≤ x) :
    1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x ∧
    1 / (8 * Real.sqrt (x + 1) * (x + 1) ^ 2) ≤ 1 / (x + 1) - 1 / (x + 1 + 1) ∧
    1 / (2 * (x + 1)) ≤ Real.log (x + 1 + 1) - Real.log (x + 1) := by
  have hs : 1 ≤ Real.sqrt (x + 1) := Real.one_le_sqrt.mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [Real.sq_sqrt hx, Real.sq_sqrt (show 0 ≤ x + 1 by positivity),
      sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]
  · field_simp
    linarith only [hx, mul_le_mul_of_nonneg_right hs (show 0 ≤ x + 1 by positivity)]
  · have h := Real.log_le_sub_one_of_pos
      (show 0 < (x + 1) / (x + 1 + 1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have : 1 / (2 * (x + 1)) ≤ 1 - (x + 1) / (x + 1 + 1) := by
      field_simp
      linarith
    linarith

lemma scalarRate {a u R B H : ℝ} {n : ℕ} {r d : ℕ → ℝ}
    (ha : 0 < a) (hu : 0 < u) (hR : 0 < R) (hB : 0 < B) (hH : 0 < H)
    (hn : 0 < n) (hd : ∀ i, d i ∈ Set.Icc 0 (R ^ 2 / 2))
    (hr : ∀ i, r i + d (i + 1) / eta a R B i ≤ d i / eta a R B i +
      eta a R B i / 2 * (2 * B ^ 2 + (delta u B H i) ^ 2 / 2 * H ^ 2) +
      delta u B H i / 2 * R * H) :
    (∑ i ∈ Finset.range n, r i) / n ≤ 2 * R * B / Real.sqrt n * max a a⁻¹ +
      a * u ^ 2 * R * B / n + u * R * B * Real.log (2 * n) / n := by
  let w (i : ℕ) := d i * 2 * B / (a * R)
  let P (i : ℕ) := (2 * R * B * max a a⁻¹ - w i) * Real.sqrt i -
    a * u ^ 2 * R * B * (1 / (i + 1 : ℝ)) + u * R * B * Real.log (i + 1 : ℝ)
  have step (i : ℕ) : r i ≤ P (i + 1) - P i := by
    have hw : w i ≤ R * B * a⁻¹ := by
      calc
        w i ≤ R ^ 2 / 2 * 2 * B / (a * R) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd i).2
            (by norm_num)) hB.le) (by positivity)
        _ = _ := by field_simp
    have hmax : w i + a * R * B ≤ 2 * R * B * max a a⁻¹ := by
      have ht := add_le_add (le_max_right a a⁻¹) (le_max_left a a⁻¹)
      linarith only [hw, mul_le_mul_of_nonneg_left ht (show 0 ≤ R * B by positivity)]
    have hm := mul_le_mul_of_nonneg_right hmax (sub_nonneg.mpr
      (Real.sqrt_le_sqrt (show (i : ℝ) ≤ i + 1 by linarith)))
    have he (j : ℕ) : d j / eta a R B i = w j * Real.sqrt (i + 1 : ℝ) := by
      dsimp [eta, w]
      field_simp
    have hv : eta a R B i / 2 * (2 * B ^ 2 + (delta u B H i) ^ 2 / 2 * H ^ 2) =
        a * R * B * (1 / (2 * Real.sqrt (i + 1 : ℝ))) +
        a * u ^ 2 * R * B * (1 / (8 * Real.sqrt (i + 1 : ℝ) * (i + 1 : ℝ) ^ 2)) := by
      dsimp [eta, delta]
      field_simp
      ring
    have hb : delta u B H i / 2 * R * H = u * R * B * (1 / (2 * (i + 1 : ℝ))) := by
      dsimp [delta]
      field_simp
    have hi := hr i
    rw [he, he, hv, hb] at hi
    obtain ⟨h₁,h₂,h₃⟩ := scalarIncrements i (by positivity)
    simp only [P, Nat.cast_add, Nat.cast_one]
    linarith only [hi, hm,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a * R * B by positivity),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a * u ^ 2 * R * B by positivity),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ u * R * B by positivity)]
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)
  rw [Finset.sum_range_sub] at hsum
  have zn : 0 ≤ w n := by
    have := (hd n).1
    dsimp [w]
    positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (show 0 < (n : ℝ) + 1 by positivity)
    (show (n : ℝ) + 1 ≤ 2 * n by linarith)
  have hzero : P 0 = -(a * u ^ 2 * R * B) := by simp [P]
  rw [hzero] at hsum
  have ht : (∑ i ∈ Finset.range n, r i) ≤
      2 * R * B * max a a⁻¹ * Real.sqrt n + a * u ^ 2 * R * B +
      u * R * B * Real.log (2 * n) := by
    dsimp only [P] at hsum
    linarith only [hsum, mul_nonneg zn (Real.sqrt_nonneg n),
      mul_le_mul_of_nonneg_left hlog (show 0 ≤ u * R * B by positivity),
      show 0 ≤ a * u ^ 2 * R * B * (1 / (n + 1 : ℝ)) by positivity]
  apply (div_le_div_of_nonneg_right ht (Nat.cast_nonneg n)).trans
  have hs : Real.sqrt n / n = 1 / Real.sqrt n := by
    rw [div_eq_div_iff (by positivity) (by positivity), Real.mul_self_sqrt
      (Nat.cast_nonneg n), one_mul]
  rw [add_div, add_div, mul_div_assoc (2 * R * B * max a a⁻¹), hs]
  exact le_of_eq (by ring)

lemma mirrorStep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {p : E → ℝ} {q : E → Cov E} {x y o : E} {g : Cov E} {a : ℝ}
    (hc : Convex ℝ C) (hy : y ∈ C) (ho : o ∈ C)
    (hd : HasFDerivWithinAt p (q y) C y)
    (hs : ‖y - x‖ ^ 2 / 2 ≤ divg p q y x) (ha : 0 < a)
    (hm : ∀ v ∈ C, a * g y + divg p q y x ≤ a * g v + divg p q v x) :
    g (x - o) + divg p q o y / a ≤ divg p q o x / a + a / 2 * ‖g‖ ^ 2 := by
  have hmin : IsMinOn (fun v => (a • g - q x) v + p v) C y := by
    refine isMinOn_iff.mpr fun v hv => ?_
    have h := hm v hv
    simp only [divg, map_sub, sub_apply, smul_apply, smul_eq_mul] at h ⊢
    linarith only [h]
  have hv := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    ((a • g - q x).hasFDerivWithinAt.add hd)
    (sub_mem_posTangentConeAt_of_segment_subset (hc.segment_subset hy ho))
  have hn := g.le_opNorm (x - y)
  rw [Real.norm_eq_abs, norm_sub_rev x y] at hn
  have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) ha.le
  simp only [divg, map_sub, add_apply, sub_apply, smul_apply, smul_eq_mul] at hv hs hb ⊢
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add, mul_add, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne']
  linarith only [hv, hs, hb, sq_nonneg (a * ‖g‖ - ‖y - x‖)]

lemma probePoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v z : E}
    {j : Cov E} {a u R L A b c d d' : ℝ} (ha : 0 < a) (_hu : 0 < u) (hr : ‖v‖ ≤ R)
    (he : |b - c| ≤ u / 2 * L * ‖z‖ ^ 2) (hA : A = ‖z‖ ^ 2 * ‖j‖)
    (hm : (b • j) v + d' / a ≤ d / a + a / 2 * ‖b • j‖ ^ 2) :
    d' / a ≤ d / a + a / 2 * (2 * ‖c • j‖ ^ 2 + u ^ 2 / 2 * L ^ 2 * A ^ 2)
      + u / 2 * R * (L * A) - (c • j) v := by
  have hδ : ‖b • j - c • j‖ ≤ u / 2 * L * A := by
    calc
      _ = ‖(b - c) • j‖ := congrArg (fun f : Cov E => ‖f‖) (sub_smul b c j).symm
      _ = ‖b - c‖ * ‖j‖ := norm_smul (b - c) j
      _ ≤ u / 2 * L * ‖z‖ ^ 2 * ‖j‖ := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right he (norm_nonneg j)
      _ = _ := by rw [hA, mul_assoc (u / 2 * L)]
  have heval : (c • j) v - (b • j) v ≤ u / 2 * R * (L * A) := by
    calc
      _ ≤ ‖(c • j - b • j) v‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖c • j - b • j‖ * ‖v‖ := (c • j - b • j).le_opNorm v
      _ ≤ u / 2 * L * A * R := by
        rw [norm_sub_rev]
        exact mul_le_mul hδ hr (norm_nonneg _) ((norm_nonneg _).trans hδ)
      _ = _ := by ring
  have he2 : ‖b • j‖ ^ 2 ≤ 2 * ‖c • j‖ ^ 2 + u ^ 2 / 2 * L ^ 2 * A ^ 2 := by
    have ht : ‖b • j‖ ≤ u / 2 * L * A + ‖c • j‖ := by
      simpa only [sub_add_cancel] using
        (norm_add_le (b • j - c • j) (c • j)).trans (add_le_add hδ le_rfl)
    apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    nlinarith only [sq_nonneg (u / 2 * L * A - ‖c • j‖)]
  linarith only [hm, mul_le_mul_of_nonneg_left he2 (half_pos ha).le, heval]

lemma smoothDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → ℝ} {G : E → Cov E} {x z : E} {L u : ℝ}
    (hc : Convex ℝ D) (hx : x ∈ D) (hz : x + u • z ∈ D)
    (hd : ∀ w ∈ D, HasFDerivWithinAt F (G w) D w)
    (hl : ∀ w ∈ D, ‖G w - G x‖ ≤ L * ‖w - x‖) (hu : 0 < u) :
    |(F (x + u • z) - F x) / u - G x z| ≤ u / 2 * L * ‖z‖ ^ 2 := by
  let w (t : ℝ) := x + t • z
  have hw : MapsTo w (Icc 0 u) D := by
    intro t ht
    have h : t / u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hu.le, (div_le_one hu).2 ht.2⟩
    simpa only [smul_smul, div_mul_cancel₀ _ hu.ne'] using hc.add_smul_mem hx hz h
  let f (t : ℝ) := F (w t) - F x - t * G x z
  let g (t : ℝ) := (G (w t) - G x) z
  have df : ∀ t ∈ Icc 0 u, HasDerivWithinAt f (g t) (Icc 0 u) t := by
    intro t ht
    have dw : HasDerivAt w z t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const z).const_add x
    have d := (hd _ (hw ht)).comp_hasDerivWithinAt t dw.hasDerivWithinAt hw
    exact (d.sub_const (F x)).sub (hasDerivAt_mul_const (G x z)).hasDerivWithinAt
  let c := L * ‖z‖ ^ 2 / 2
  have db : ∀ t : ℝ, HasDerivAt (fun s => s * s * c) ((t + t) * c) t := by
    intro t
    simpa only [one_mul, mul_one] using! ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const c
  have bound : ∀ t ∈ Ico 0 u, ‖g t‖ ≤ (t + t) * c := by
    intro t ht
    refine ((G (w t) - G x).le_opNorm z).trans ?_
    refine (mul_le_mul_of_nonneg_right (hl _ (hw (Ico_subset_Icc_self ht))) (norm_nonneg z)).trans ?_
    simp only [w, c, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact le_of_eq (by ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (df t ht).continuousWithinAt)
    (fun t ht => (df t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [f, w]) db bound (right_mem_Icc.mpr hu.le)
  rw [div_sub' hu.ne', abs_div, abs_of_pos hu, div_le_iff₀ hu, ← Real.norm_eq_abs]
  exact h.trans (le_of_eq (by dsimp [c]; ring))

structure Probe (E A : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace A] where
  C : Set E
  o : E
  p : E → ℝ
  q : E → Cov E
  D : A → Set E
  F : A → E → ℝ
  g : A → E → Cov E
  G : A → E → Cov E
  J : E → Cov E
  L : A → ℝ
  P : Measure A
  μ : Measure E
  R : ℝ
  G₀ : ℝ
  S : ℝ
  L₀ : ℝ
  M : ℝ
  a : ℝ
  u : ℝ

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [MeasurableSpace A]

noncomputable def Probe.obj (v : Probe E A) (x : E) := ∫ s, v.F s x ∂v.P
noncomputable def Probe.B (v : Probe E A) := v.G₀ * Real.sqrt v.S
noncomputable def Probe.H (v : Probe E A) := v.L₀ * v.M
noncomputable def Probe.step (v : Probe E A) := eta v.a v.R v.B
noncomputable def Probe.width (v : Probe E A) := delta v.u v.B v.H
noncomputable def Probe.dist (v : Probe E A) := divg v.p v.q v.o

noncomputable def Probe.est (v : Probe E A) (i : ℕ) (x : E) (s : A) (z : E) :=
  ((v.F s (x + v.width i • z) - v.F s x) / v.width i) • v.J z

open Filter Topology

def Probe.ray (v : Probe E A) (x : E) (s : A) (z : E) : Prop :=
  (∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • z ∈ v.D s) ∧
  Tendsto (fun t : ℝ => (v.F s (x + t • z) - v.F s x) / t)
    (𝓝[>] (0 : ℝ)) (𝓝 (v.G s x z))

def Probe.regular (v : Probe E A) (x : E) : Prop :=
  ∀ᵐ s ∂v.P, ∀ᵐ z ∂v.μ, v.ray x s z ∧ v.ray x s (-z)

structure Valid (v : Probe E A) : Prop where
  a : 0 < v.a
  u : 0 < v.u
  R : 0 < v.R
  G : 0 < v.G₀
  S : 0 < v.S
  L : 0 < v.L₀
  M : 0 < v.M
  cvx : Convex ℝ v.C
  opt : v.o ∈ v.C
  least : ∀ x ∈ v.C, v.obj v.o ≤ v.obj x
  diff : ∀ x ∈ v.C, HasFDerivWithinAt v.p (v.q x) v.C x
  strong : ∀ x ∈ v.C, ∀ y ∈ v.C, ‖x - y‖ ^ 2 / 2 ≤ divg v.p v.q x y
  cap : ∀ x ∈ v.C, v.dist x ≤ v.R ^ 2 / 2
  intF : ∀ x ∈ v.C, Integrable (fun s => v.F s x) v.P
  sel : ∀ x ∈ v.C, AEStronglyMeasurable (fun s => v.g s x) v.P
  dir : AEStronglyMeasurable v.J v.μ
  sub : ∀ x ∈ v.C, ∀ᵐ s ∂v.P, ∀ y ∈ v.D s, v.F s x + v.g s x (y - x) ≤ v.F s y
  bound : ∀ x ∈ v.C, AvgLe v.P (fun s => ‖v.g s x‖ ^ 2) (v.G₀ ^ 2)
  lip : RMS v.P v.L v.L₀
  moment : RMS v.μ (fun z => ‖z‖ ^ 2 * ‖v.J z‖) v.M
  iso : ∀ (g : Cov E) (w : E), Integrable (fun z => (g z • v.J z) w) v.μ ∧
    (∫ z, (g z • v.J z) w ∂v.μ) = g w
  spread : ∀ g : Cov E, AvgLe v.μ (fun z => ‖g z • v.J z‖ ^ 2) (v.S * ‖g‖ ^ 2)
  smooth : ∀ᵐ s ∂v.P, 0 ≤ v.L s ∧ v.C ⊆ v.D s ∧ ConvexOn ℝ (v.D s) (v.F s) ∧
    (∀ x ∈ v.D s, HasFDerivWithinAt (v.F s) (v.G s x) (v.D s) x) ∧
    ∀ x ∈ v.D s, ∀ y ∈ v.D s, ‖v.G s x - v.G s y‖ ≤ v.L s * ‖x - y‖
  support : ∀ᵐ z ∂v.μ, ∀ x ∈ v.C, ∀ s, x + v.width 0 • z ∈ v.D s
  directions : (∀ x ∈ v.C, ∀ᵐ s ∂v.P, ∀ z, v.ray x s z) ∨
    v.C ⊆ closure {x | x ∈ v.C ∧ v.regular x}

structure PathMD (v : Probe E A) {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω)
    (θ : ℕ → Ω → E) (X : ℕ → Ω → A) (Z : ℕ → Ω → E) : Prop where
  mem : ∀ i w, θ i w ∈ v.C
  mx : ∀ i, Measurable (θ i)
  ms : ∀ i, Measurable (X i)
  mz : ∀ i, Measurable (Z i)
  fresh : ∀ i, m.map (fun w => ((⟨θ i w, mem i w⟩ : v.C), X i w, Z i w)) =
    (m.map (fun w => (⟨θ i w, mem i w⟩ : v.C))).prod (v.P.prod v.μ)
  go : ∀ i, ∀ᵐ w ∂m, ∀ y ∈ v.C,
    let g := v.est i (θ i w) (X i w) (Z i w)
    v.step i * g (θ (i+1) w) + divg v.p v.q (θ (i+1) w) (θ i w) ≤
    v.step i * g y + divg v.p v.q y (θ i w)

-- [REPAIR] SAFE_GENERALIZATION. Real normed spaces, dual operator norm.
-- In coordinates J z = (w ↦ zᵀw) is continuous. Other measurable J
-- satisfying the same moments also work. Only fixed-x measurability
-- and sample support of B's selection g (53–65, 2313–2322) are used.
-- [REPAIR] IMPLICIT_GUARD. Positive schedules and denominators (31–32,
-- 109–113, 302–306), finite stated expectations. In E use classical
-- gradients at base points (140–153, 1574–1595, 1611–1624). With +∞
-- off D the directional limits must be finite. One-sided smooth
-- extensions alone need not give the bound.
-- [REPAIR] SAFE_GENERALIZATION. The second branch needs two ray limits
-- only a.e. on a dense subset of C. Only g has the B moment bound.
-- Its transfer to G is proved, including at boundary limits.
-- [REPAIR] SAFE_GENERALIZATION. Zero-based measurable iterates
-- (1488–1497), product law from fresh independent draws, a.e. support
-- and actual minimizations. No global measurable transition is assumed.
-- With minimizers given we can drop compactness and closedness.
def claim_1 : Prop :=
  ∀ (V T Ω : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [MeasurableSpace T] [MeasurableSpace Ω]
    [BorelSpace V] [SecondCountableTopology V]
    (v : Probe V T) [IsProbabilityMeasure v.P] [IsProbabilityMeasure v.μ]
    (m : Measure Ω) [IsProbabilityMeasure m]
    (θ : ℕ → Ω → V) (X : ℕ → Ω → T) (Z : ℕ → Ω → V),
    Valid v → PathMD v m θ X Z → ∀ n : ℕ, 0 < n →
    (∫ w, v.obj ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, θ i w) - v.obj v.o ∂m) ≤
      2 * v.R * (v.G₀ * Real.sqrt v.S) / Real.sqrt n * max v.a v.a⁻¹ +
      v.a * v.u ^ 2 * v.R * (v.G₀ * Real.sqrt v.S) / n +
      v.u * v.R * (v.G₀ * Real.sqrt v.S) * Real.log (2 * n) / n

variable {v : Probe E A}

lemma Valid.bpos (h : Valid v) : 0 < v.B := mul_pos h.G (Real.sqrt_pos.2 h.S)

lemma Valid.hpos (h : Valid v) : 0 < v.H := mul_pos h.L h.M

lemma Valid.stepPos (h : Valid v) (i : ℕ) : 0 < v.step i := by
  have := h.bpos
  exact div_pos (mul_pos h.a h.R) (by positivity)

lemma Valid.widthPos (h : Valid v) (i : ℕ) : 0 < v.width i :=
  div_pos (div_pos (mul_pos h.u h.bpos) h.hpos) (by positivity)

lemma Valid.bounds (h : Valid v) {x : E} (hx : x ∈ v.C) :
    v.dist x ∈ Icc 0 (v.R ^ 2 / 2) :=
  ⟨le_trans (by positivity) (h.strong _ h.opt _ hx), h.cap _ hx⟩

lemma Valid.radius (h : Valid v) {x : E} (hx : x ∈ v.C) : ‖x - v.o‖ ≤ v.R := by
  have ht := (h.strong _ h.opt _ hx).trans (h.cap _ hx)
  rw [norm_sub_rev] at ht
  exact le_of_sq_le_sq (by linarith only [ht]) h.R.le

lemma Valid.dense (h : Valid v) {x : E} (hx : x ∈ v.C) :
    ∃ y : ℕ → E, (∀ n, y n ∈ v.C ∧ v.regular (y n)) ∧ Tendsto y atTop (𝓝 x) := by
  rcases h.directions with hd | hd
  · refine ⟨fun _ => x, fun _ => ⟨hx, ?_⟩, tendsto_const_nhds⟩
    filter_upwards [hd x hx] with s hs
    exact ae_of_all _ fun z => ⟨hs z, hs (-z)⟩
  · exact mem_closure_iff_seq_limit.mp (hd hx)

lemma ray_le {x z : E} {s : A}
    (hs : ∀ y ∈ v.D s, v.F s x + v.g s x (y - x) ≤ v.F s y)
    (hr : v.ray x s z) : v.g s x z ≤ v.G s x z := by
  refine ge_of_tendsto hr.2 ?_
  filter_upwards [hr.1, self_mem_nhdsWithin] with t ht hp
  change 0 < t at hp
  have hu := hs _ ht
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hu
  rw [le_div_iff₀ hp]
  linarith only [hu]

lemma Valid.same (h : Valid v) {x : E} (hx : x ∈ v.C) (hr : v.regular x) :
    ∀ᵐ s ∂v.P, v.g s x = v.G s x := by
  filter_upwards [h.sub _ hx, hr] with s hs he
  have ht : ∀ᵐ z ∂v.μ, v.g s x z = v.G s x z := by
    filter_upwards [he] with z hz
    refine le_antisymm (ray_le hs hz.1) ?_
    simpa only [map_neg, neg_le_neg_iff] using ray_le hs hz.2
  ext w
  rw [← (h.iso (v.g s x) w).2, ← (h.iso (v.G s x) w).2]
  apply integral_congr_ae
  filter_upwards [ht] with z hz
  rw [hz]

lemma Valid.contGrad (h : Valid v) : ∀ᵐ s ∂v.P, ContinuousOn (v.G s) (v.D s) := by
  filter_upwards [h.smooth] with s hs
  obtain ⟨hl, _, _, _, hd⟩ := hs
  apply LipschitzOnWith.continuousOn (K := ⟨v.L s, hl⟩)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact hd x hx y hy

lemma Valid.grad (h : Valid v) {x : E} (hx : x ∈ v.C) :
    AEStronglyMeasurable (fun s => v.G s x) v.P ∧
    AvgLe v.P (fun s => ‖v.G s x‖ ^ 2) (v.G₀ ^ 2) ∧
    ∀ᵐ s ∂v.P, v.F s x - v.F s v.o ≤ v.G s x (x - v.o) := by
  obtain ⟨y, hy, ht⟩ := h.dense hx
  have he : ∀ᵐ s ∂v.P, Tendsto (fun n => v.g s (y n)) atTop (𝓝 (v.G s x)) ∧
      v.F s x - v.F s v.o ≤ v.G s x (x - v.o) := by
    filter_upwards [h.smooth, h.contGrad, ae_all_iff.2 (fun n => h.sub _ (hy n).1),
      ae_all_iff.2 (fun n => h.same (hy n).1 (hy n).2)] with s hs hc hb he
    obtain ⟨_, hd, _, hf, _⟩ := hs
    have hu : Tendsto y atTop (𝓝[v.D s] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
        (Eventually.of_forall fun n => hd (hy n).1)
    have hh : ContinuousOn (fun w => v.G s w (w - v.o)) (v.D s) :=
      hc.clm_apply (continuousOn_id.sub continuousOn_const)
    simp_rw [he]
    refine ⟨(hc _ (hd hx)).tendsto.comp hu, le_of_tendsto_of_tendsto'
      (((hf _ (hd hx)).continuousWithinAt.tendsto.comp hu).sub_const (v.F s v.o))
      ((hh _ (hd hx)).tendsto.comp hu) ?_⟩
    intro n
    have hn := hb n _ (hd h.opt)
    rw [he n, ← neg_sub, map_neg] at hn
    change v.F s (y n) - v.F s v.o ≤ v.G s (y n) (y n - v.o)
    linarith only [hn]
  have hm : AEStronglyMeasurable (fun s => v.G s x) v.P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => h.sel _ (hy n).1) (he.mono fun _ hs => hs.1)
  refine ⟨hm, ?_, he.mono fun _ hs => hs.2⟩
  have hi : (∫⁻ s, ENNReal.ofReal (‖v.G s x‖ ^ 2) ∂v.P) ≤ ENNReal.ofReal (v.G₀ ^ 2) := by
    have ht := lintegral_liminf_le' (u := atTop) (fun n => (h.bound _ (hy n).1).1.1.aemeasurable.ennreal_ofReal)
    refine (lintegral_congr_ae ?_).trans_le (ht.trans (liminf_le_of_frequently_le'
      (.of_forall fun n => ?_)))
    · filter_upwards [he] with s hs
      exact (ENNReal.tendsto_ofReal (hs.1.norm.pow 2)).liminf_eq.symm
    · have hb := h.bound _ (hy n).1
      exact (ofReal_integral_eq_lintegral_ofReal hb.1
        (ae_of_all _ fun s => sq_nonneg _)).symm.trans_le (ENNReal.ofReal_le_ofReal hb.2)
  have hn : 0 ≤ᵐ[v.P] fun s => ‖v.G s x‖ ^ 2 := ae_of_all _ fun _ => sq_nonneg _
  have hk : Integrable (fun s => ‖v.G s x‖ ^ 2) v.P :=
    ⟨hm.norm.pow 2, (hasFiniteIntegral_iff_ofReal hn).2 (hi.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hk, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    ((ofReal_integral_eq_lintegral_ofReal hk hn).trans_le hi)⟩

lemma Valid.joint [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure v.P] [IsProbabilityMeasure v.μ]
    (h : Valid v) (m : Measure v.C) [IsProbabilityMeasure m] :
    AEStronglyMeasurable (fun b : v.C × A × E => v.G b.2.1 b.1)
      (m.prod (v.P.prod v.μ)) := by
  let W := v.C × A × E
  let M := m.prod (v.P.prod v.μ)
  let f (x : v.C) (b : W) := v.G b.2.1 x
  have hf (x : v.C) : AEStronglyMeasurable (f x) M :=
    (h.grad x.property).1.comp_fst.comp_snd
  have hx : StronglyMeasurable (fun b : W => b.1) := measurable_fst.stronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n b => f (hx.approx n b) b) ?_ ?_
  · intro n
    let t := hx.approx n
    let r (b : W) : t.range := ⟨t b, t.mem_range_self b⟩
    have hk := stronglyMeasurable_uncurry_of_countable (ι := t.range)
      (fun x => (hf x.val).stronglyMeasurable_mk)
    have hr : Measurable r := t.measurable.subtype_mk
    apply (hk.comp_measurable (hr.prodMk measurable_id)).aestronglyMeasurable.congr
    filter_upwards [ae_all_iff.2 (fun x : t.range => (hf x.val).ae_eq_mk)] with b hb
    exact (hb (r b)).symm
  · have H : ∀ᵐ s ∂v.P, Continuous (fun x : v.C => v.G s x) := by
      filter_upwards [h.smooth, h.contGrad] with s hs hc
      exact continuousOn_iff_continuous_domRestrict.mp (hc.mono hs.2.1)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae H)] with b hb
    exact (hb.tendsto b.1).comp (hx.tendsto_approx b)

lemma Valid.objSlope [IsProbabilityMeasure v.P] (h : Valid v) {x y : E}
    (hx : x ∈ v.C) (hy : y ∈ v.C) :
    v.obj x - v.obj y ≤ (v.G₀ ^ 2 + 1) * ‖x - y‖ := by
  have hi := h.bound _ hx
  have hk := integral_mono_ae ((h.intF _ hx).sub' (h.intF _ hy))
    ((hi.1.add (integrable_const (1 : ℝ))).mul_const ‖x - y‖) (by
      filter_upwards [h.sub _ hx, h.smooth] with s hs hd
      have hb := hs y (hd.2.1 hy)
      rw [← neg_sub, map_neg] at hb
      change v.F s x - v.F s y ≤ (‖v.g s x‖ ^ 2 + 1) * ‖x - y‖
      have ht := (v.g s x).le_opNorm (x - y)
      rw [Real.norm_eq_abs] at ht
      refine le_trans (show v.F s x - v.F s y ≤ v.g s x (x - y) by linarith only [hb]) ?_
      exact ((le_abs_self _).trans ht).trans (mul_le_mul_of_nonneg_right
        (by nlinarith only [sq_nonneg (‖v.g s x‖ - 1), norm_nonneg (v.g s x)])
        (norm_nonneg _)))
  rw [integral_sub (h.intF _ hx) (h.intF _ hy), integral_mul_const,
    integral_add' hi.1 (integrable_const _), integral_const, probReal_univ, one_smul] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right (add_le_add hi.2 le_rfl) (norm_nonneg _))

lemma Valid.objCont [IsProbabilityMeasure v.P] (h : Valid v) : ContinuousOn v.obj v.C := by
  apply LipschitzOnWith.continuousOn (K := ⟨v.G₀ ^ 2 + 1, by positivity⟩)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have hl := h.objSlope hy hx
  rw [norm_sub_rev] at hl
  exact ⟨by change -((v.G₀ ^ 2 + 1) * ‖x - y‖) ≤ v.obj x - v.obj y; linarith, h.objSlope hx hy⟩

omit [NormedSpace ℝ E] in
lemma measWithin [BorelSpace E] {W : Type} [MeasurableSpace W] {x : W → E}
    {C : Set E} {f : E → ℝ} (hc : ContinuousOn f C) (hm : Measurable x)
    (hx : ∀ w, x w ∈ C) : Measurable (fun w => f (x w)) :=
  (continuousOn_iff_continuous_domRestrict.mp hc).measurable.comp (hm.codRestrict hx)

lemma Valid.divMeas [BorelSpace E] [SecondCountableTopology E]
    {W : Type} [MeasurableSpace W] {x : W → E}
    (h : Valid v) (hm : Measurable x) (hx : ∀ w, x w ∈ v.C) :
    Measurable (fun w => v.dist (x w)) := by
  have hp : ContinuousOn v.p v.C := fun u hu => (h.diff _ hu).continuousWithinAt
  let a (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let y (w : W) (t : ℝ) := x w + t • (v.o - x w)
  have hy (w : W) : MapsTo (y w) (Icc 0 1) v.C := by
    intro t ht
    apply h.cvx.add_smul_mem (hx w) _ ht
    simpa using h.opt
  have ha (n : ℕ) : a n ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [a]; positivity, div_le_self zero_le_one (by simp)⟩
  let f (n : ℕ) (w : W) := (v.p (y w (a n)) - v.p (x w)) / a n
  have hf (n : ℕ) : Measurable (f n) := by
    have hu : Measurable (fun w => y w (a n)) :=
      hm.add ((measurable_const.sub hm).const_smul (a n))
    exact ((measWithin hp hu (fun w => hy w (ha n))).sub (measWithin hp hm hx)).div_const _
  have hl : Tendsto f atTop (𝓝 (fun w => v.q (x w) (v.o - x w))) := by
    refine tendsto_pi_nhds.2 fun w => ?_
    have hd : HasFDerivWithinAt v.p (v.q (x w)) v.C (y w 0) := by
      simpa only [y, zero_smul, add_zero] using h.diff _ (hx w)
    have dy : HasDerivAt (y w) (v.o - x w) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (v.o - x w)).const_add (x w)
    have dh := hd.comp_hasDerivWithinAt 0 dy.hasDerivWithinAt (hy w)
    have ht : Tendsto a atTop (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => ⟨ha n, ne_of_gt (by dsimp [a]; positivity)⟩)
    simpa only [f, y, Function.comp_def, slope_def_field, sub_zero, zero_smul, add_zero]
      using (hasDerivWithinAt_iff_tendsto_slope.mp dh).comp ht
  exact (measurable_const.sub (measWithin hp hm hx)).sub (measurable_of_tendsto_metrizable hf hl)

lemma Valid.perturb (h : Valid v) {x z : E} {D : Set E} (hc : Convex ℝ D)
    (hx : x ∈ D) (hz : x + v.width 0 • z ∈ D) (i : ℕ) : x + v.width i • z ∈ D := by
  have h₀ := h.widthPos 0
  have hw : v.width i ≤ v.width 0 := by
    simp only [Probe.width, delta, Nat.cast_zero, zero_add, div_one]
    exact div_le_self (div_pos (mul_pos h.u h.bpos) h.hpos).le (by simp)
  have ht : v.width i / v.width 0 ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos (h.widthPos i) h₀).le, (div_le_one h₀).mpr hw⟩
  simpa only [smul_smul, div_mul_cancel₀ _ h₀.ne'] using hc.add_smul_mem hx hz ht

noncomputable def Probe.cost (v : Probe E A) (i : ℕ) :=
  v.step i / 2 * (2 * v.B ^ 2 + v.width i ^ 2 / 2 * v.H ^ 2) +
  v.width i / 2 * v.R * v.H

noncomputable def envelope (a u R : ℝ) (b : ℝ × E × E × Cov E × Cov E × ℝ) :=
  let z := b.2.2.1
  let j := b.2.2.2.2.1
  let L := b.2.2.2.2.2
  let g := b.2.2.2.1 z • j
  let r := ‖z‖ ^ 2 * ‖j‖
  max 0 (min (R ^ 2 / 2) (a * (b.1 / a + a / 2 *
    (2 * ‖g‖ ^ 2 + u ^ 2 / 2 * L ^ 2 * r ^ 2) + u / 2 * R * (L * r) - g b.2.1)))

noncomputable def Probe.K (v : Probe E A) (i : ℕ) (b : v.C × A × E) :=
  envelope (v.step i) (v.width i) v.R
    (v.dist b.1, b.1.val - v.o, b.2.2, v.G b.2.1 b.1, v.J b.2.2, v.L b.2.1)

lemma Probe.knn (v : Probe E A) (i : ℕ) (b : v.C × A × E) : 0 ≤ v.K i b :=
  le_max_left _ _

lemma Valid.kInt [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure v.P] [IsProbabilityMeasure v.μ]
    (h : Valid v) (i : ℕ) (m : Measure v.C) [IsProbabilityMeasure m] :
    Integrable (v.K i) (m.prod (v.P.prod v.μ)) := by
  let W := v.C × A × E
  have hx : Measurable (fun b : W => b.1.val) := measurable_subtype_coe.comp measurable_fst
  have hz : Measurable (fun b : W => b.2.2) := measurable_snd.comp measurable_snd
  have hm : Measurable (fun b : W => b.1.val - v.o) := hx.sub measurable_const
  have hd := h.divMeas hx (fun b => b.1.property)
  have hc : Continuous (envelope (E := E) (v.step i) (v.width i) v.R) := by
    unfold envelope
    fun_prop
  refine Integrable.of_bound ?_ (v.R ^ 2 / 2) ?_
  · exact hc.comp_aestronglyMeasurable (hd.aestronglyMeasurable.prodMk
      (hm.aestronglyMeasurable.prodMk (hz.aestronglyMeasurable.prodMk ((h.joint m).prodMk
      (h.dir.comp_snd.comp_snd.prodMk h.lip.1.comp_fst.comp_snd)))))
  · exact ae_of_all _ fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (v.knn i b)]
      exact max_le (by positivity) (min_le_left _ _)

lemma Valid.draw [IsProbabilityMeasure v.μ] (h : Valid v) (i : ℕ) {x : E} (hx : x ∈ v.C) :
    ∀ᵐ s ∂v.P, (∫ z, v.K i (⟨x,hx⟩,s,z) ∂v.μ) / v.step i ≤ v.dist x / v.step i +
    v.step i / 2 * (2 * v.S * ‖v.G s x‖ ^ 2 +
      v.width i ^ 2 / 2 * v.M ^ 2 * v.L s ^ 2) +
    v.width i / 2 * v.R * v.M * v.L s - (v.F s x - v.F s v.o) := by
  filter_upwards [h.smooth, (h.grad hx).2.2] with s hs ht
  have hl := hs.1
  have hp := h.stepPos i
  have hw := h.widthPos i
  have hr := h.R
  obtain ⟨hi, he⟩ := h.iso (v.G s x) (x - v.o)
  have hb := takeMean (f := fun z => v.K i (⟨x,hx⟩,s,z)) (d := v.dist x)
    (e := v.step i / 2) (b := 2) (c := v.width i ^ 2 / 2 * v.L s ^ 2)
    (t := v.width i / 2 * v.R * v.L s)
    hp (by positivity) (by norm_num) (by positivity) (by positivity)
    (h.spread (v.G s x)) h.moment h.M hi (fun z => v.knn i (⟨x,hx⟩,s,z))
  have hb' := hb (by
    refine ae_of_all _ fun z => ?_
    rw [mul_assoc (v.width i / 2 * v.R) (v.L s), div_le_iff₀ hp, mul_comm _ (v.step i)]
    refine max_le ?_ (min_le_right _ _)
    apply mul_nonneg hp.le
    let g := v.G s x z • v.J z
    have he := g.le_opNorm (x - v.o)
    rw [Real.norm_eq_abs] at he
    have hd := h.strong _ h.opt _ hx
    rw [norm_sub_rev] at hd
    have hy : g (x - v.o) ≤ v.dist x / v.step i + v.step i / 2 * ‖g‖ ^ 2 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hp]
      change _ ≤ divg v.p v.q v.o x
      linarith only [hd, sq_nonneg (v.step i * ‖g‖ - ‖x - v.o‖),
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) hp.le]
    apply sub_nonneg.mpr
    refine hy.trans (le_add_of_le_of_nonneg (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (half_pos hp).le)) (by positivity))
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
      (by positivity))
  rw [he] at hb'
  linarith only [hb', ht]

lemma Valid.fixed [IsProbabilityMeasure v.P] [IsProbabilityMeasure v.μ]
    (h : Valid v) (i : ℕ) {x : E} (hx : x ∈ v.C) :
    (∫ s, ∫ z, v.K i (⟨x,hx⟩,s,z) ∂v.μ ∂v.P) / v.step i ≤
      v.dist x / v.step i + v.cost i - (v.obj x - v.obj v.o) := by
  have hp := h.stepPos i
  have hw := h.widthPos i
  have hr := h.R
  have hS := h.S
  have hm := h.M
  have hb := takeMean (f := fun s => ∫ z, v.K i (⟨x,hx⟩,s,z) ∂v.μ) (d := v.dist x)
    (e := v.step i / 2) (b := 2 * v.S) (c := v.width i ^ 2 / 2 * v.M ^ 2)
    (t := v.width i / 2 * v.R * v.M)
    hp (by positivity) (by positivity) (by positivity) (by positivity)
    (h.grad hx).2.1 h.lip h.L ((h.intF _ hx).sub' (h.intF _ h.opt))
    (fun s => integral_nonneg fun z => v.knn i (⟨x,hx⟩,s,z)) (h.draw i hx)
  rw [integral_sub (h.intF _ hx) (h.intF _ h.opt)] at hb
  unfold Probe.cost Probe.obj Probe.B Probe.H
  rw [mul_pow v.G₀, Real.sq_sqrt hS.le]
  linarith only [hb]

noncomputable def Probe.gap (v : Probe E A) (x : E) := v.obj x - v.obj v.o

lemma Valid.gapCvx (h : Valid v) : ConvexOn ℝ v.C v.gap := by
  have hc : ConvexOn ℝ v.C v.obj := by
    refine integral_convexOn_of_integrand_ae (f := v.F) h.cvx ?_ h.intF
    filter_upwards [h.smooth] with s hs
    exact hs.2.2.1.subset hs.2.1 h.cvx
  exact hc.sub (concaveOn_const (v.obj v.o) h.cvx)

lemma Valid.gapBounds [IsProbabilityMeasure v.P] (h : Valid v) {x : E} (hx : x ∈ v.C) :
    v.gap x ∈ Icc 0 ((v.G₀ ^ 2 + 1) * v.R) :=
  ⟨sub_nonneg.mpr (h.least _ hx), (h.objSlope hx h.opt).trans
    (mul_le_mul_of_nonneg_left (h.radius hx) (by positivity))⟩

variable {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
  {θ : ℕ → Ω → E} {X : ℕ → Ω → A} {Z : ℕ → Ω → E} [BorelSpace E]

lemma PathMD.gapInt [IsProbabilityMeasure v.P] (p : PathMD v m θ X Z) (h : Valid v) (i : ℕ) :
    Integrable (fun w => v.gap (θ i w)) m :=
  boundedProb ((measWithin h.objCont (p.mx i) (p.mem i)).sub measurable_const)
    (fun w => h.gapBounds (p.mem i w))

variable [SecondCountableTopology E]
lemma PathMD.distInt (p : PathMD v m θ X Z) (h : Valid v) (i : ℕ) :
    Integrable (fun w => v.dist (θ i w)) m :=
  boundedProb (h.divMeas (p.mx i) (p.mem i)) (fun w => h.bounds (p.mem i w))

lemma PathMD.recursion [IsProbabilityMeasure v.P] [IsProbabilityMeasure v.μ]
    (p : PathMD v m θ X Z) (h : Valid v) (i : ℕ) :
    (∫ w, v.gap (θ i w) ∂m) + (∫ w, v.dist (θ (i+1) w) ∂m) / v.step i ≤
      (∫ w, v.dist (θ i w) ∂m) / v.step i + v.cost i := by
  let x (w : Ω) : v.C := ⟨θ i w, p.mem i w⟩
  have hx : Measurable x := (p.mx i).codRestrict (p.mem i)
  have hf : MeasurePreserving (fun w => (x w, X i w, Z i w)) m
      ((m.map x).prod (v.P.prod v.μ)) := ⟨hx.prodMk ((p.ms i).prodMk (p.mz i)), p.fresh i⟩
  have hp := h.stepPos i
  have hnext := freshLaw hx hf (h.kInt i (m.map x)) (p.distInt h (i+1)) (by
      filter_upwards [p.go i, hf.quasiMeasurePreserving.snd.fst.ae h.smooth,
        hf.quasiMeasurePreserving.snd.snd.ae h.support] with w hw hs hz
      obtain ⟨_, hd, hc, hu, hl⟩ := hs
      have h₁ := p.mem i w
      have h₂ := p.mem (i+1) w
      have ht := h.widthPos i
      have he := smoothDiff hc.1 (hd h₁) (h.perturb hc.1 (hd h₁) (hz _ h₁ _) i)
        hu (fun y hy => hl _ hy _ (hd h₁)) ht
      have hh := mirrorStep h.cvx h₂ h.opt (h.diff _ h₂) (h.strong _ h₂ _ h₁) hp hw
      refine le_max_of_le_right (le_min (h.cap _ h₂) ?_)
      rw [mul_comm (v.step i), ← div_le_iff₀ hp]
      exact probePoint hp ht (h.radius h₁) he rfl hh)
  have hd := (p.distInt h i).div_const (v.step i)
  have hc := hd.add (integrable_const (v.cost i))
  have hg := p.gapInt h i
  have hle := integral_mono_of_nonneg
    (ae_of_all m fun w => div_nonneg
      (integral_nonneg fun s => integral_nonneg fun z => v.knn i (x w,s,z)) hp.le)
    (hc.sub hg) (ae_of_all m fun w => h.fixed i (p.mem i w))
  rw [integral_div, integral_sub' hc hg, integral_add' hd (integrable_const _),
    integral_div, integral_const, probReal_univ, one_smul] at hle
  rw [add_comm]
  exact (add_le_add (div_le_div_of_nonneg_right hnext hp.le) le_rfl).trans
    (le_sub_iff_add_le.mp hle)

lemma PathMD.distBounds (p : PathMD v m θ X Z) (h : Valid v) (i : ℕ) :
    (∫ w, v.dist (θ i w) ∂m) ∈ Icc 0 (v.R ^ 2 / 2) := by
  refine ⟨integral_nonneg fun w => (h.bounds (p.mem i w)).1, ?_⟩
  have hm := integral_mono (p.distInt h i) (integrable_const (v.R ^ 2 / 2))
    (fun w => (h.bounds (p.mem i w)).2)
  simpa only [integral_const, probReal_univ, one_smul] using hm

lemma PathMD.average [IsProbabilityMeasure v.P]
    (p : PathMD v m θ X Z) (h : Valid v) {n : ℕ} (hn : 0 < n) :
    (∫ w, v.gap ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, θ i w) ∂m) ≤
      (∑ i ∈ Finset.range n, ∫ w, v.gap (θ i w) ∂m) / n := by
  let y (w : Ω) := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, θ i w
  have h₀ : ∀ _i ∈ Finset.range n, 0 ≤ (1 : ℝ) := fun _ _ => zero_le_one
  have h₁ : 0 < ∑ _i ∈ Finset.range n, (1 : ℝ) := by simpa using hn
  have hy : ∀ w, y w ∈ v.C := fun w => by
    simpa [Finset.centerMass, y] using
      h.cvx.centerMass_mem (z := fun i => θ i w) h₀ h₁ (fun i _ => p.mem i w)
  have hmy : Measurable y :=
    (Finset.measurable_fun_sum (Finset.range n) (fun i _ => p.mx i)).const_smul (n : ℝ)⁻¹
  have hi : Integrable (fun w => v.gap (y w)) m :=
    boundedProb ((measWithin h.objCont hmy hy).sub measurable_const) (fun w => h.gapBounds (hy w))
  have hf : ∀ i ∈ Finset.range n, Integrable (fun w => v.gap (θ i w)) m :=
    fun i _ => p.gapInt h i
  have hj : ∀ w, v.gap (y w) ≤ (∑ i ∈ Finset.range n, v.gap (θ i w)) / n := fun w => by
    simpa [Finset.centerMass, y, smul_eq_mul, div_eq_inv_mul, Function.comp_def] using
      h.gapCvx.map_centerMass_le (p := fun i => θ i w) h₀ h₁ (fun i _ => p.mem i w)
  have hm := integral_mono hi ((integrable_finsetSum _ hf).div_const (n : ℝ)) hj
  rw [integral_div, integral_finsetSum _ hf] at hm
  exact hm

theorem prove_claim_1 : claim_1 := by
  intro V T U _ _ _ _ _ _ _ data _ _ law _ xs obs zs h p n hn
  exact (p.average h hn).trans (scalarRate (B := data.B) (H := data.H)
    (r := fun i => ∫ w, data.gap (xs i w) ∂law)
    (d := fun i => ∫ w, data.dist (xs i w) ∂law)
    h.a h.u h.R h.bpos h.hpos hn (p.distBounds h)
    (fun i => by simpa only [Probe.cost, Probe.step, Probe.width, add_assoc] using p.recursion h i))

end Audit.A11463
