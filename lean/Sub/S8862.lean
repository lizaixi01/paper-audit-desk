import Mathlib
import Audit.A4079

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8862

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=4, max_chunk=631, total_lines=1929)

-- === MODULE: M00_Det.lean ===
open scoped RealInnerProductSpace ENNReal
open Finset MeasureTheory ProbabilityTheory Audit.A4079

lemma sc7_avg_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    scAvg (fun _ : Fin N => c) = c := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [scAvg, hNr]

lemma sc7_avg_nonneg {N : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ scAvg v := by
  unfold scAvg
  exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (sum_nonneg fun i _ => hv i)

lemma sc7_avg_mono {N : ℕ} {u v : Fin N → ℝ} (huv : ∀ i, u i ≤ v i) :
    scAvg u ≤ scAvg v := by
  unfold scAvg
  exact smul_le_smul_of_nonneg_left (sum_le_sum fun i _ => huv i)
    (inv_nonneg.mpr (Nat.cast_nonneg N))

lemma sc7_avg_add {N : ℕ} (u v : Fin N → ℝ) :
    scAvg (fun i => u i + v i) = scAvg u + scAvg v := by
  simp [scAvg, sum_add_distrib, mul_add]

lemma sc7_avg_sub {N : ℕ} (u v : Fin N → ℝ) :
    scAvg (fun i => u i - v i) = scAvg u - scAvg v := by
  simp [scAvg, sum_sub_distrib, mul_sub]

lemma sc7_avg_mul_left {N : ℕ} (c : ℝ) (u : Fin N → ℝ) :
    scAvg (fun i => c * u i) = c * scAvg u := by
  simp [scAvg, mul_sum, mul_left_comm]

lemma sc7_avg_sum_comm {N K : ℕ} (u : Fin N → Fin K → ℝ) :
    scAvg (fun i => scAvg (fun k => u i k)) = scAvg (fun k => scAvg (fun i => u i k)) := by
  simp only [scAvg, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  ring

lemma sc7_avg_var_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 0 < N) (v : Fin N → E) :
    scAvg (fun i => ‖v i - scAvg v‖ ^ 2) ≤ scAvg (fun i => ‖v i‖ ^ 2) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ i : Fin N, ‖v i - scAvg v‖ ^ 2 =
      (∑ i : Fin N, ‖v i‖ ^ 2) - (N : ℝ) * ‖scAvg v‖ ^ 2 := by
    have h1 : ∀ i : Fin N, ‖v i - scAvg v‖ ^ 2 =
        ‖v i‖ ^ 2 - 2 * ⟪v i, scAvg v⟫ + ‖scAvg v‖ ^ 2 := fun i => norm_sub_sq_real _ _
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumv : ∑ i : Fin N, v i = (N : ℝ) • scAvg v := by
      simp [scAvg, hNr]
    rw [hsumv, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  change (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - scAvg v‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i‖ ^ 2
  rw [hsum]
  have hnn : 0 ≤ (N : ℝ) * ‖scAvg v‖ ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
  have : (∑ i : Fin N, ‖v i‖ ^ 2) - (N : ℝ) * ‖scAvg v‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
    linarith
  exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (Nat.cast_nonneg N))

lemma sc7_descent_of_smooth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → E} {β : ℝ}
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let φ : ℝ → ℝ := fun s =>
    f (x + s • d) - f x - s * ⟪g x, d⟫ - β / 2 * s ^ 2 * ‖d‖ ^ 2
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (⟪g (x + s • d) - g x, d⟫ - β * s * ‖d‖ ^ 2) s := by
    intro s
    have hline : HasDerivAt (fun r : ℝ => x + r • d) d s := by
      simpa using (hasDerivAt_id s |>.smul_const d).const_add x
    have hf : HasDerivAt (fun r : ℝ => f (x + r • d)) ⟪g (x + s • d), d⟫ s := by
      have hfg := (hg (x + s • d)).hasFDerivAt.comp_hasDerivAt s hline
      exact hfg.congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])
    have hl1 : HasDerivAt (fun r : ℝ => r * ⟪g x, d⟫) ⟪g x, d⟫ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪g x, d⟫
    have hsq : HasDerivAt (fun r : ℝ => β / 2 * r ^ 2 * ‖d‖ ^ 2) (β * s * ‖d‖ ^ 2) s := by
      have h1 := ((hasDerivAt_pow 2 s).const_mul (β / 2)).mul_const (‖d‖ ^ 2)
      convert h1 using 1
      ring
    have hsub := ((hf.sub_const (f x)).sub hl1).sub hsq
    convert hsub using 1
    rw [inner_sub_left]
  have hnonpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv φ s ≤ 0 := by
    intro s hs
    rw [(hderiv s).deriv]
    have hcs : ⟪g (x + s • d) - g x, d⟫ ≤ ‖g (x + s • d) - g x‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlb : ‖g (x + s • d) - g x‖ ≤ β * ‖s • d‖ := by
      simpa [add_sub_cancel_left] using hlip (x + s • d) x
    have hsn : ‖s • d‖ = s * ‖d‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
    have hmul : ‖g (x + s • d) - g x‖ * ‖d‖ ≤ β * s * ‖d‖ ^ 2 := by
      rw [hsn] at hlb
      calc ‖g (x + s • d) - g x‖ * ‖d‖
          ≤ β * (s * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hlb (norm_nonneg d)
        _ = β * s * ‖d‖ ^ 2 := by ring
    linarith
  have hanti : AntitoneOn φ (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt)
      (fun s hs => hnonpos s (interior_subset hs))
  have h10 : φ 1 ≤ φ 0 := hanti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [φ, one_smul, zero_smul, add_zero, sub_self, one_mul, zero_mul, one_pow,
    zero_pow (by decide : 2 ≠ 0), mul_zero, d, add_sub_cancel] at h10
  linarith

lemma sc7_grad_sq_le_two_beta {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → E} {β : ℝ} {a : E} (hβ : 0 < β)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖)
    (hmin : ∀ x, f a ≤ f x) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * β * (f x - f a) := by
  let w : E := x - β⁻¹ • g x
  have h1 := sc7_descent_of_smooth hg hlip x w
  have h2 := hmin w
  have hsub : w - x = -(β⁻¹ • g x) := by simp [w]
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)] at h1
  have hcalc : f x + -(β⁻¹ * ‖g x‖ ^ 2) + β / 2 * (β⁻¹ * ‖g x‖) ^ 2 =
      f x - (2 * β)⁻¹ * ‖g x‖ ^ 2 := by
    field_simp [hβ.ne']
    ring
  rw [hcalc] at h1
  have h3 : (2 * β)⁻¹ * ‖g x‖ ^ 2 ≤ f x - f a := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * β by positivity)
  have h5 : 2 * β * ((2 * β)⁻¹ * ‖g x‖ ^ 2) = ‖g x‖ ^ 2 := by
    field_simp [hβ.ne']
  linarith

lemma sc7_cocoercive_of_smooth_conv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → E} {β μ : ℝ}
    (hβ : 0 < β) (hμ : 0 ≤ μ)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖)
    (hcv : ∀ x y, f x + ⟪g x, y - x⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ f y) (x y : E) :
    β⁻¹ * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := by
  have half : ∀ u v : E, (2 * β)⁻¹ * ‖g v - g u‖ ^ 2 ≤ f v - f u - ⟪g u, v - u⟫ := by
    intro u v
    let φ : E → ℝ := fun z => f z - ⟪g u, z⟫
    let gφ : E → E := fun z => g z - g u
    have hgφ : ∀ z, HasGradientAt φ (gφ z) z := by
      intro z
      have hlin : HasFDerivAt (fun z : E => ⟪g u, z⟫) (InnerProductSpace.toDual ℝ E (g u)) z := by
        have heq : InnerProductSpace.toDual ℝ E (g u) = innerSL ℝ (g u) := by
          ext w; simp [InnerProductSpace.toDual_apply_apply]
        rw [heq]; exact (innerSL ℝ (g u)).hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((hg z).hasFDerivAt.sub hlin).congr_fderiv (by simp [gφ, map_sub])
    have hlipφ : ∀ z₁ z₂, ‖gφ z₁ - gφ z₂‖ ≤ β * ‖z₁ - z₂‖ := by
      intro z₁ z₂
      simpa [gφ] using hlip z₁ z₂
    have hminφ : ∀ z, φ u ≤ φ z := by
      intro z
      have hc := hcv u z
      have hnn : 0 ≤ μ / 2 * ‖u - z‖ ^ 2 := by positivity
      simp only [φ]
      rw [inner_sub_right] at hc
      linarith
    have hb := sc7_grad_sq_le_two_beta hβ hgφ hlipφ hminφ v
    have hdiff : φ v - φ u = f v - f u - ⟪g u, v - u⟫ := by
      simp only [φ, inner_sub_right]
      ring
    rw [hdiff] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ (2 * β)⁻¹ by positivity)
    have hlhs : (2 * β)⁻¹ * (2 * β * (f v - f u - ⟪g u, v - u⟫)) = f v - f u - ⟪g u, v - u⟫ := by
      field_simp [hβ.ne']
    linarith
  have h1 := half x y
  have h2 := half y x
  rw [norm_sub_rev (g x) (g y)] at h2
  have hsum : ⟪g x, y - x⟫ + ⟪g y, x - y⟫ = -⟪g x - g y, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]
    ring
  have hadd : β⁻¹ * ‖g y - g x‖ ^ 2 = (2 * β)⁻¹ * ‖g y - g x‖ ^ 2 + (2 * β)⁻¹ * ‖g y - g x‖ ^ 2 := by
    field_simp [hβ.ne']
    ring
  rw [norm_sub_rev (g x) (g y)]
  linarith

lemma sc7_mu_le_beta {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → E} {β μ : ℝ}
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖)
    (hcv : ∀ x y, f x + ⟪g x, y - x⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ f y)
    (hne : ∃ e : E, e ≠ 0) : μ ≤ β := by
  rcases hne with ⟨e, he⟩
  have h1 := hcv 0 e
  have h2 := sc7_descent_of_smooth hg hlip 0 e
  rw [norm_sub_rev] at h1
  have hpos : 0 < ‖e - 0‖ ^ 2 := by
    rw [sub_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr he)
  nlinarith

lemma sc7_three_point {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → E} {β μ : ℝ}
    (hμ : 0 ≤ μ) (hμβ : μ ≤ β)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖)
    (hcv : ∀ x y, f x + ⟪g x, y - x⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ f y)
    (a x y : E) :
    ⟪g y, a - x⟫ ≤ f a - f x - μ / 4 * ‖x - a‖ ^ 2 + β * ‖y - x‖ ^ 2 := by
  have hsplit : ⟪g y, a - x⟫ = ⟪g y, a - y⟫ + ⟪g y, y - x⟫ := by
    rw [← inner_add_right]
    congr 1
    abel
  have hc := hcv y a
  have hd := sc7_descent_of_smooth hg hlip y x
  rw [show x - y = -(y - x) by abel, inner_neg_right, norm_neg] at hd
  have hsq : ‖x - a‖ ^ 2 ≤ 2 * ‖y - a‖ ^ 2 + 2 * ‖y - x‖ ^ 2 := by
    have htri : ‖x - a‖ ≤ ‖y - x‖ + ‖y - a‖ := by
      rw [show x - a = (y - a) - (y - x) by abel]
      calc ‖(y - a) - (y - x)‖ ≤ ‖y - a‖ + ‖y - x‖ := norm_sub_le _ _
        _ = ‖y - x‖ + ‖y - a‖ := add_comm _ _
    have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖y - x‖ - ‖y - a‖)]
  have hm : -(μ / 2 * ‖y - a‖ ^ 2) ≤ -(μ / 4 * ‖x - a‖ ^ 2) + μ / 2 * ‖y - x‖ ^ 2 := by
    nlinarith
  have hmb : μ / 2 * ‖y - x‖ ^ 2 + β / 2 * ‖y - x‖ ^ 2 ≤ β * ‖y - x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y - x‖]
  linarith

-- === MODULE: M01_Prob.lean ===
lemma sc7_indepFun_prod_left {Ω α β γ : Type}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hXm : Measurable X) (hYm : Measurable Y) (hZm : Measurable Z)
    (hX_YZ : IndepFun X (fun w => (Y w, Z w)) P)
    (hY_Z : IndepFun Y Z P) :
    IndepFun (fun w => (X w, Y w)) Z P := by
  have hXY_m : Measurable (fun w => (X w, Y w)) := hXm.prodMk hYm
  have hX_Y : IndepFun X Y P := hX_YZ.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map hXY_m.aemeasurable hZm.aemeasurable]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (hXY_m.prodMk hZm) (hs.prod ht),
    Measure.map_apply hXY_m hs, Measure.map_apply hZm ht]
  have hpi : IsPiSystem (Set.image2 (· ×ˢ ·) {a : Set α | MeasurableSet a}
      {b : Set β | MeasurableSet b}) := by
    rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ _
    exact ⟨a₁ ∩ a₂, ha₁.inter ha₂, b₁ ∩ b₂, hb₁.inter hb₂, Set.prod_inter_prod.symm⟩
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm hpi ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have h1 : (fun w => ((X w, Y w), Z w)) ⁻¹' ((a ×ˢ b) ×ˢ t) =
        X ⁻¹' a ∩ (fun w => (Y w, Z w)) ⁻¹' (b ×ˢ t) := by
      ext w; simp [and_assoc]
    have h2 : (fun w => (Y w, Z w)) ⁻¹' (b ×ˢ t) = Y ⁻¹' b ∩ Z ⁻¹' t := rfl
    have h3 : (fun w => (X w, Y w)) ⁻¹' (a ×ˢ b) = X ⁻¹' a ∩ Y ⁻¹' b := rfl
    rw [h1, hX_YZ.measure_inter_preimage_eq_mul a (b ×ˢ t) ha (hb.prod ht),
      h2, hY_Z.measure_inter_preimage_eq_mul b t hb ht,
      h3, hX_Y.measure_inter_preimage_eq_mul a b ha hb, mul_assoc]
  · intro v hv ih
    have hdisj : Disjoint ((fun w => ((X w, Y w), Z w)) ⁻¹' (v ×ˢ t))
        ((fun w => ((X w, Y w), Z w)) ⁻¹' (vᶜ ×ˢ t)) := by
      rw [Set.disjoint_left]
      intro w hw1 hw2
      exact hw2.1 hw1.1
    have hunion : ((fun w => ((X w, Y w), Z w)) ⁻¹' (v ×ˢ t)) ∪
        ((fun w => ((X w, Y w), Z w)) ⁻¹' (vᶜ ×ˢ t)) = Z ⁻¹' t := by
      ext w
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff]
      tauto
    have hsum1 : P ((fun w => ((X w, Y w), Z w)) ⁻¹' (v ×ˢ t)) +
        P ((fun w => ((X w, Y w), Z w)) ⁻¹' (vᶜ ×ˢ t)) = P (Z ⁻¹' t) := by
      rw [← measure_union hdisj ((hXY_m.prodMk hZm) (hv.compl.prod ht)), hunion]
    have hsum2 : P ((fun w => (X w, Y w)) ⁻¹' v) +
        P ((fun w => (X w, Y w)) ⁻¹' vᶜ) = 1 := by
      rw [← measure_union (by rw [Set.preimage_compl]; exact disjoint_compl_right) (hXY_m hv.compl)]
      simp
    have hfin : P ((fun w => (X w, Y w)) ⁻¹' v) * P (Z ⁻¹' t) ≠ ∞ :=
      ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)
    have heq : P ((fun w => (X w, Y w)) ⁻¹' v) * P (Z ⁻¹' t) +
        P ((fun w => (X w, Y w)) ⁻¹' vᶜ) * P (Z ⁻¹' t) = P (Z ⁻¹' t) := by
      rw [← add_mul, hsum2, one_mul]
    rw [ih] at hsum1
    exact (ENNReal.add_right_inj hfin).mp (hsum1.trans heq.symm)
  · intro f hdisj hmeas ih
    have hpre_disj : Pairwise (fun i j => Disjoint
        ((fun w => ((X w, Y w), Z w)) ⁻¹' (f i ×ˢ t))
        ((fun w => ((X w, Y w), Z w)) ⁻¹' (f j ×ˢ t))) := fun i j hij =>
      Set.disjoint_left.mpr fun w h1 h2 => Set.disjoint_left.mp (hdisj hij) h1.1 h2.1
    have hpre_disj2 : Pairwise (fun i j => Disjoint
        ((fun w => (X w, Y w)) ⁻¹' f i) ((fun w => (X w, Y w)) ⁻¹' f j)) := fun i j hij =>
      Set.disjoint_left.mpr fun w h1 h2 => Set.disjoint_left.mp (hdisj hij) h1 h2
    have h1 : (fun w => ((X w, Y w), Z w)) ⁻¹' ((⋃ i, f i) ×ˢ t) =
        ⋃ i, (fun w => ((X w, Y w), Z w)) ⁻¹' (f i ×ˢ t) := by
      ext w; simp
    have h2 : (fun w => (X w, Y w)) ⁻¹' (⋃ i, f i) =
        ⋃ i, (fun w => (X w, Y w)) ⁻¹' f i := by
      ext w; simp
    rw [h1, measure_iUnion hpre_disj (fun i => (hXY_m.prodMk hZm) ((hmeas i).prod ht)),
      h2, measure_iUnion hpre_disj2 (fun i => hXY_m (hmeas i)), ← ENNReal.tsum_mul_right]
    exact tsum_congr ih

lemma sc7_indepFun_erase_coord {Ω E T : Type}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {N K : ℕ}
    {X : Ω → E} {z : Fin N × Fin K → Ω → T}
    (hXm : Measurable X) (hzm : ∀ j, Measurable (z j))
    (hXz : IndepFun X (fun w j => z j w) P) (hz : iIndepFun z P)
    (j₀ : Fin N × Fin K) :
    IndepFun (fun w => (X w, fun j : (univ.erase j₀ : Finset (Fin N × Fin K)) => z j.1 w))
      (z j₀) P := by
  let S : Finset (Fin N × Fin K) := univ.erase j₀
  have hY_m : Measurable (fun w (j : S) => z j.1 w) :=
    measurable_pi_iff.mpr fun j => hzm j.1
  have hY_Z : IndepFun (fun w (j : S) => z j.1 w) (z j₀) P := by
    have hdisj : Disjoint S ({j₀} : Finset (Fin N × Fin K)) := by simp [S]
    have h := hz.indepFun_finset S {j₀} hdisj hzm
    exact h.comp measurable_id (measurable_pi_apply ⟨j₀, mem_singleton_self j₀⟩)
  have hX_YZ : IndepFun X (fun w => (fun j : S => z j.1 w, z j₀ w)) P := by
    let φ : (Fin N × Fin K → T) → (S → T) × T := fun g => (fun j => g j.1, g j₀)
    have hφ : Measurable φ :=
      (measurable_pi_iff.mpr fun j => measurable_pi_apply j.1).prodMk (measurable_pi_apply j₀)
    exact hXz.comp measurable_id hφ
  exact sc7_indepFun_prod_left hXm hY_m (hzm j₀) hX_YZ hY_Z

lemma sc7_indep_inner_zero {Ω E T α : Type}
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → α} {Z : Ω → T} {aFn yFn : α → E} {U : E → T → E} {g : E → E}
    (hWm : Measurable W) (hZm : Measurable Z) (hInd : IndepFun W Z P)
    (ha : Measurable aFn) (hy : Measurable yFn)
    (hUm : Measurable (Function.uncurry U)) (hgm : Measurable g)
    (hmean : ∀ y, Integrable (fun w => U y (Z w)) P ∧ (∫ w, U y (Z w) ∂P) = g y)
    (hint : Integrable (fun w => ⟪aFn (W w), U (yFn (W w)) (Z w) - g (yFn (W w))⟫) P) :
    (∫ w, ⟪aFn (W w), U (yFn (W w)) (Z w) - g (yFn (W w))⟫ ∂P) = 0 := by
  let φ : α × T → ℝ := fun p => ⟪aFn p.1, U (yFn p.1) p.2 - g (yFn p.1)⟫
  have hφm : Measurable φ :=
    (ha.comp measurable_fst).inner
      ((hUm.comp ((hy.comp measurable_fst).prodMk measurable_snd)).sub (hgm.comp (hy.comp measurable_fst)))
  have hmap : P.map (fun w => (W w, Z w)) = (P.map W).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hWm.aemeasurable hZm.aemeasurable).mp hInd
  have hint_prod : Integrable φ ((P.map W).prod (P.map Z)) := by
    rw [← hmap]
    exact (integrable_map_measure hφm.aestronglyMeasurable (hWm.prodMk hZm).aemeasurable).mpr hint
  have heq : (∫ w, φ (W w, Z w) ∂P) = ∫ p, φ p ∂((P.map W).prod (P.map Z)) := by
    rw [← hmap, integral_map (hWm.prodMk hZm).aemeasurable hφm.aestronglyMeasurable]
  change (∫ w, φ (W w, Z w) ∂P) = 0
  rw [heq, integral_prod φ hint_prod]
  have hzero : ∀ u : α, (∫ t, φ (u, t) ∂(P.map Z)) = 0 := by
    intro u
    have hfm : Measurable (fun t : T => ⟪aFn u, U (yFn u) t - g (yFn u)⟫) :=
      measurable_const.inner ((hUm.comp (measurable_const.prodMk measurable_id)).sub measurable_const)
    change (∫ t, ⟪aFn u, U (yFn u) t - g (yFn u)⟫ ∂(P.map Z)) = 0
    let L : E →L[ℝ] ℝ := innerSL ℝ (aFn u)
    have hsub_in : (fun w => ⟪aFn u, U (yFn u) (Z w) - g (yFn u)⟫) =
        fun w => L (U (yFn u) (Z w)) - L (g (yFn u)) := by
      ext w; simp [L, inner_sub_right]
    have hcomm : (∫ w, L (U (yFn u) (Z w)) ∂P) = L (∫ w, U (yFn u) (Z w) ∂P) :=
      L.integral_comp_comm (hmean (yFn u)).1
    rw [integral_map hZm.aemeasurable hfm.aestronglyMeasurable, hsub_in,
      integral_sub (L.integrable_comp (hmean (yFn u)).1) (integrable_const _),
      hcomm, (hmean (yFn u)).2, integral_const]
    simp [probReal_univ]
  simp [hzero]

lemma sc7_indep_var_le {Ω E T α : Type}
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → α} {Z : Ω → T} {yFn : α → E} {U : E → T → E} {g : E → E} {σ : ℝ}
    (hWm : Measurable W) (hZm : Measurable Z) (hInd : IndepFun W Z P)
    (hy : Measurable yFn) (hUm : Measurable (Function.uncurry U)) (hgm : Measurable g)
    (hvar : ∀ y, (∫ w, ‖U y (Z w) - g y‖ ^ 2 ∂P) ≤ σ ^ 2)
    (hint : Integrable (fun w => ‖U (yFn (W w)) (Z w) - g (yFn (W w))‖ ^ 2) P) :
    (∫ w, ‖U (yFn (W w)) (Z w) - g (yFn (W w))‖ ^ 2 ∂P) ≤ σ ^ 2 := by
  let φ : α × T → ℝ := fun p => ‖U (yFn p.1) p.2 - g (yFn p.1)‖ ^ 2
  have hφm : Measurable φ :=
    ((hUm.comp ((hy.comp measurable_fst).prodMk measurable_snd)).sub
      (hgm.comp (hy.comp measurable_fst))).norm.pow_const 2
  have hmap : P.map (fun w => (W w, Z w)) = (P.map W).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hWm.aemeasurable hZm.aemeasurable).mp hInd
  have hint_prod : Integrable φ ((P.map W).prod (P.map Z)) := by
    rw [← hmap]
    exact (integrable_map_measure hφm.aestronglyMeasurable (hWm.prodMk hZm).aemeasurable).mpr hint
  have heq : (∫ w, φ (W w, Z w) ∂P) = ∫ p, φ p ∂((P.map W).prod (P.map Z)) := by
    rw [← hmap, integral_map (hWm.prodMk hZm).aemeasurable hφm.aestronglyMeasurable]
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hWm MeasurableSet.univ]; simp⟩
  change (∫ w, φ (W w, Z w) ∂P) ≤ σ ^ 2
  rw [heq, integral_prod φ hint_prod]
  calc (∫ u, (∫ t, φ (u, t) ∂(P.map Z)) ∂(P.map W))
      ≤ ∫ _u, σ ^ 2 ∂(P.map W) := by
        refine integral_mono hint_prod.integral_prod_left (integrable_const _) fun u => ?_
        have hfm : Measurable (fun t : T => ‖U (yFn u) t - g (yFn u)‖ ^ 2) :=
          ((hUm.comp (measurable_const.prodMk measurable_id)).sub measurable_const).norm.pow_const 2
        change (∫ t, ‖U (yFn u) t - g (yFn u)‖ ^ 2 ∂(P.map Z)) ≤ σ ^ 2
        rw [integral_map hZm.aemeasurable hfm.aestronglyMeasurable]
        exact hvar (yFn u)
    _ = σ ^ 2 := by simp

lemma sc7_sum_powersetCard_elem {N S : ℕ} (hN : 0 < N) (hS : 0 < S) (hSN : S ≤ N)
    (f : Fin N → ℝ) :
    (N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S, ∑ i ∈ J, f i =
      (S : ℝ) / (N : ℝ) * ∑ i : Fin N, f i := by
  have hcnt : ∀ i : Fin N,
      ((univ : Finset (Fin N)).powersetCard S |>.filter (fun J => i ∈ J)).card =
        (N - 1).choose (S - 1) := by
    intro i
    have hbij : ((univ.erase i).powersetCard (S - 1)).image (insert i) =
        (univ.powersetCard S).filter (fun J => i ∈ J) := by
      ext J
      simp only [mem_image, mem_powersetCard, mem_filter, true_and, subset_univ]
      constructor
      · rintro ⟨K, ⟨hKsub, hKcard⟩, rfl⟩
        have hiK : i ∉ K := fun h => by
          have := hKsub h; simp at this
        refine ⟨?_, mem_insert_self i K⟩
        rw [card_insert_of_notMem hiK, hKcard]; omega
      · rintro ⟨hJcard, hiJ⟩
        refine ⟨J.erase i, ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩, ?_⟩,
          insert_erase hiJ⟩
        rw [card_erase_of_mem hiJ, hJcard]
    rw [← hbij, card_image_of_injOn]
    · rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    · intro A hA B hB hAB
      have hiA : i ∉ A := fun h => by
        have := (mem_powersetCard.mp hA).1 h; simp at this
      have hiB : i ∉ B := fun h => by
        have := (mem_powersetCard.mp hB).1 h; simp at this
      simpa [erase_insert hiA, erase_insert hiB] using congrArg (fun K => K.erase i) hAB
  have hswap : ∑ J ∈ (univ : Finset (Fin N)).powersetCard S, ∑ i ∈ J, f i =
      ((N - 1).choose (S - 1) : ℝ) * ∑ i : Fin N, f i := by
    have : ∀ J : Finset (Fin N), ∑ i ∈ J, f i = ∑ i : Fin N, if i ∈ J then f i else 0 := by
      intro J; simp
    simp_rw [this]
    rw [sum_comm]
    simp_rw [← sum_filter, sum_const, nsmul_eq_mul, hcnt, mul_sum]
    simp
  rw [hswap, ← mul_assoc]
  congr 1
  have hch_pos : (0 : ℝ) < (N.choose S : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hSN)
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hid : S * N.choose S = N * (N - 1).choose (S - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n s).symm
  have hidr : (S : ℝ) * (N.choose S : ℝ) = (N : ℝ) * ((N - 1).choose (S - 1) : ℝ) := by
    exact_mod_cast hid
  field_simp [hch_pos.ne', hNr]
  linarith

lemma sc7_sum_powersetCard_pair {N S : ℕ} (hN : 0 < N) (hS : 0 < S) (hSN : S ≤ N)
    (f : Fin N → Fin N → ℝ) :
    (N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
        ∑ i ∈ J, ∑ j ∈ J, (if i = j then 0 else f i j) =
      ((S : ℝ) * ((S : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) *
        ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else f i j) := by
  by_cases hS2 : S < 2
  · have hS1 : S = 1 := by omega
    subst hS1
    have hlhs : ∑ J ∈ (univ : Finset (Fin N)).powersetCard 1,
        ∑ i ∈ J, ∑ j ∈ J, (if i = j then 0 else f i j) = 0 := by
      refine sum_eq_zero fun J hJ => sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
      rw [ite_eq_left (Finset.card_le_one.mp (mem_powersetCard.mp hJ).2.le i hi j hj)]
    simp [hlhs]
  · have hSge2 : 2 ≤ S := by omega
    have hNge2 : 2 ≤ N := le_trans hSge2 hSN
    have hcnt : ∀ i j : Fin N, i ≠ j →
        ((univ : Finset (Fin N)).powersetCard S |>.filter (fun J => i ∈ J ∧ j ∈ J)).card =
          (N - 2).choose (S - 2) := by
      intro i j hij
      let R : Finset (Fin N) := (univ.erase i).erase j
      have hbij : (R.powersetCard (S - 2)).image (fun K => insert i (insert j K)) =
          (univ.powersetCard S).filter (fun J => i ∈ J ∧ j ∈ J) := by
        ext J
        simp only [mem_image, mem_powersetCard, mem_filter, true_and, subset_univ]
        constructor
        · rintro ⟨K, ⟨hKsub, hKcard⟩, rfl⟩
          have hjK : j ∉ K := fun h => (mem_erase.mp (hKsub h)).1 rfl
          have hiK : i ∉ K := fun h => (mem_erase.mp (mem_erase.mp (hKsub h)).2).1 rfl
          have hiIns : i ∉ insert j K := by simp [hij, hiK]
          refine ⟨?_, mem_insert_self i _, mem_insert_of_mem (mem_insert_self j K)⟩
          rw [card_insert_of_notMem hiIns, card_insert_of_notMem hjK, hKcard]; omega
        · rintro ⟨hJcard, hiJ, hjJ⟩
          have hjJe : j ∈ J.erase i := mem_erase.mpr ⟨hij.symm, hjJ⟩
          refine ⟨(J.erase i).erase j, ⟨fun x hx =>
            mem_erase.mpr ⟨(mem_erase.mp hx).1,
              mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hx).2).1, mem_univ x⟩⟩, ?_⟩, ?_⟩
          · rw [card_erase_of_mem hjJe, card_erase_of_mem hiJ, hJcard]; omega
          · rw [insert_erase hjJe, insert_erase hiJ]
      rw [← hbij, card_image_of_injOn]
      · rw [card_powersetCard, show R.card = N - 2 by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
            card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega]
      · intro A hA B hB hAB
        have hjA : j ∉ A := fun h => (mem_erase.mp ((mem_powersetCard.mp hA).1 h)).1 rfl
        have hiA : i ∉ A := fun h => (mem_erase.mp (mem_erase.mp ((mem_powersetCard.mp hA).1 h)).2).1 rfl
        have hjB : j ∉ B := fun h => (mem_erase.mp ((mem_powersetCard.mp hB).1 h)).1 rfl
        have hiB : i ∉ B := fun h => (mem_erase.mp (mem_erase.mp ((mem_powersetCard.mp hB).1 h)).2).1 rfl
        have h1 := congrArg (fun K => (K.erase i).erase j) hAB
        simpa [erase_insert (show i ∉ insert j A by simp [hij, hiA]),
          erase_insert (show i ∉ insert j B by simp [hij, hiB]),
          erase_insert hjA, erase_insert hjB] using h1
    have hswap : ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
        ∑ i ∈ J, ∑ j ∈ J, (if i = j then 0 else f i j) =
        ((N - 2).choose (S - 2) : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else f i j) := by
      have hterm : ∀ J : Finset (Fin N), ∑ i ∈ J, ∑ j ∈ J, (if i = j then 0 else f i j) =
          ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else if (i ∈ J ∧ j ∈ J) then f i j else 0 := by
        intro J
        calc ∑ i ∈ J, ∑ j ∈ J, (if i = j then 0 else f i j)
            = ∑ i ∈ J, ∑ j : Fin N, if j ∈ J then (if i = j then 0 else f i j) else 0 :=
              sum_congr rfl fun _ _ => by simp
          _ = ∑ i : Fin N, if i ∈ J then ∑ j : Fin N, if j ∈ J then (if i = j then 0 else f i j) else 0 else 0 := by
              simp
          _ = ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else if (i ∈ J ∧ j ∈ J) then f i j else 0 := by
              refine sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ J
              · rw [ite_eq_left hi]
                refine sum_congr rfl fun j _ => ?_
                by_cases hij : i = j <;> simp [hi, hij]
              · rw [ite_eq_right hi]
                simp [hi]
      rw [sum_congr rfl fun J _ => hterm J]
      rw [sum_comm]
      calc ∑ i : Fin N, ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
            ∑ j : Fin N, (if i = j then 0 else if (i ∈ J ∧ j ∈ J) then f i j else 0)
          = ∑ i : Fin N, ∑ j : Fin N, ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
              (if i = j then 0 else if (i ∈ J ∧ j ∈ J) then f i j else 0) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N, ((N - 2).choose (S - 2) : ℝ) * (if i = j then 0 else f i j) := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            by_cases hij : i = j
            · simp [hij]
            · simp only [hij, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul, hcnt i j hij]
        _ = ((N - 2).choose (S - 2) : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else f i j) := by
            simp_rw [mul_sum]
    rw [hswap, ← mul_assoc]
    congr 1
    have hch_pos : (0 : ℝ) < (N.choose S : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hSN)
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge2
      linarith
    have hid1 : S * N.choose S = N * (N - 1).choose (S - 1) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n s).symm
    have hid2 : (S - 1) * (N - 1).choose (S - 1) = (N - 1) * (N - 2).choose (S - 2) := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show N - 1 ≠ 0 by omega)
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (show S - 1 ≠ 0 by omega)
      have hn' : N - 2 = n := by omega
      have hs' : S - 2 = s := by omega
      rw [hn, hs, hn', hs']
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n s).symm
    have hid1r : (S : ℝ) * (N.choose S : ℝ) = (N : ℝ) * ((N - 1).choose (S - 1) : ℝ) := by
      exact_mod_cast hid1
    have hid2r : ((S : ℝ) - 1) * ((N - 1).choose (S - 1) : ℝ) =
        ((N : ℝ) - 1) * ((N - 2).choose (S - 2) : ℝ) := by
      have hsubN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have hsubS : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ S), Nat.cast_one]
      rw [← hsubN, ← hsubS]
      exact_mod_cast hid2
    field_simp [hch_pos.ne', hNr, hNm1]
    nlinarith

lemma sc7_subset_avg_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N S : ℕ} (hN : 0 < N) (hS : 0 < S) (hSN : S ≤ N) (v : Fin N → E) :
    (N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
        ‖(S : ℝ)⁻¹ • ∑ i ∈ J, v i‖ ^ 2 ≤
      ‖scAvg v‖ ^ 2 + 2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) * scAvg (fun i => ‖v i‖ ^ 2) := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hN1 : N = 1
  · subst hN1
    have hS1 : S = 1 := by omega
    subst hS1
    have hpc : ((univ : Finset (Fin 1)).powersetCard 1) = {univ} := by
      ext J
      simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_card J (by simpa using h), fun h => by simp [h]⟩
    change (1 : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin 1)).powersetCard 1,
      ‖(1 : ℝ)⁻¹ • ∑ i ∈ J, v i‖ ^ 2 ≤ _
    rw [hpc]
    simp [scAvg]
  · have hNge2 : 2 ≤ N := by omega
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge2
      linarith
    have hexp : ∀ J : Finset (Fin N), ‖∑ i ∈ J, v i‖ ^ 2 =
        (∑ i ∈ J, ‖v i‖ ^ 2) + ∑ i ∈ J, ∑ j ∈ J, (if i = j then 0 else ⟪v i, v j⟫) := by
      intro J
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_erase_add _ _ hi]
      have hrest : ∑ j ∈ J.erase i, ⟪v i, v j⟫ =
          ∑ j ∈ J, (if i = j then 0 else ⟪v i, v j⟫) := by
        rw [← sum_erase_add _ _ hi]
        simp only [↓reduceIte, add_zero]
        refine sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1.symm]
      rw [hrest, real_inner_self_eq_norm_sq, add_comm]
    have hfull : ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else ⟪v i, v j⟫) =
        (N : ℝ) ^ 2 * ‖scAvg v‖ ^ 2 - ∑ i : Fin N, ‖v i‖ ^ 2 := by
      have h := hexp univ
      have hnorm : ‖∑ i : Fin N, v i‖ ^ 2 = (N : ℝ) ^ 2 * ‖scAvg v‖ ^ 2 := by
        have hv : ∑ i : Fin N, v i = (N : ℝ) • scAvg v := by simp [scAvg, hNr]
        rw [hv, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg N), mul_pow]
      linarith
    have hnorm_smul : ∀ J : Finset (Fin N),
        ‖(S : ℝ)⁻¹ • ∑ i ∈ J, v i‖ ^ 2 = (S : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ J, v i‖ ^ 2 := by
      intro J
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S)), mul_pow]
    simp_rw [hnorm_smul, ← mul_sum, hexp, sum_add_distrib]
    rw [mul_left_comm (N.choose S : ℝ)⁻¹ ((S : ℝ)⁻¹ ^ 2), mul_add,
      sc7_sum_powersetCard_elem hN hS hSN, sc7_sum_powersetCard_pair hN hS hSN, hfull]
    have hvar_eq : scAvg (fun i => ‖v i - scAvg v‖ ^ 2) =
        scAvg (fun i => ‖v i‖ ^ 2) - ‖scAvg v‖ ^ 2 := by
      have h1 : ∀ i : Fin N, ‖v i - scAvg v‖ ^ 2 =
          ‖v i‖ ^ 2 - 2 * ⟪v i, scAvg v⟫ + ‖scAvg v‖ ^ 2 := fun i => norm_sub_sq_real _ _
      change (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - scAvg v‖ ^ 2 =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i‖ ^ 2 - ‖scAvg v‖ ^ 2
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsumv : ∑ i : Fin N, v i = (N : ℝ) • scAvg v := by simp [scAvg, hNr]
      rw [hsumv, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hNr]
      ring
    have halg : (S : ℝ)⁻¹ ^ 2 *
        ((S : ℝ) / (N : ℝ) * ∑ i : Fin N, ‖v i‖ ^ 2 +
          (S : ℝ) * ((S : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) *
            ((N : ℝ) ^ 2 * ‖scAvg v‖ ^ 2 - ∑ i : Fin N, ‖v i‖ ^ 2)) =
        ‖scAvg v‖ ^ 2 + ((N : ℝ) - (S : ℝ)) / ((S : ℝ) * ((N : ℝ) - 1)) *
          (scAvg (fun i => ‖v i‖ ^ 2) - ‖scAvg v‖ ^ 2) := by
      simp only [scAvg, smul_eq_mul]
      field_simp [hSr, hNr, hNm1_pos.ne']
      ring
    rw [halg, ← hvar_eq]
    have hcoef_le : ((N : ℝ) - (S : ℝ)) / ((S : ℝ) * ((N : ℝ) - 1)) ≤
        2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) := by
      have hNS : 0 ≤ (N : ℝ) - (S : ℝ) := by
        have : (S : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSN
        linarith
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge2
      have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
      rw [show 1 - (S : ℝ) / (N : ℝ) = ((N : ℝ) - (S : ℝ)) / (N : ℝ) by field_simp [hNr]]
      field_simp [hSpos.ne', hNm1_pos.ne', hNr]
      nlinarith
    have hv_le := sc7_avg_var_le hN v
    have hv_nn : 0 ≤ scAvg (fun i => ‖v i - scAvg v‖ ^ 2) := sc7_avg_nonneg fun _ => sq_nonneg _
    have h2nn : 0 ≤ 2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) := by
      have hSNr : (S : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSN
      have : (S : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr hSNr
      positivity
    linarith [mul_le_mul hcoef_le hv_le hv_nn h2nn]

lemma sc7_subset_avg_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N S : ℕ} {α : Type} [MeasurableSpace α]
    {I : Ω → Finset (Fin N)} {W : Ω → α}
    (hIm : Measurable I) (_hWm : Measurable W) (hInd : IndepFun I W P)
    (hcard : ∀ w, (I w).card = S)
    (hunif : ∀ J : Finset (Fin N), J.card = S → P.real {w | I w = J} = 1 / (N.choose S : ℝ))
    {G : Finset (Fin N) → α → ℝ} (hGm : ∀ J, Measurable (G J))
    (hGint : ∀ J ∈ (univ : Finset (Fin N)).powersetCard S, Integrable (fun w => G J (W w)) P) :
    (∫ w, G (I w) (W w) ∂P) =
      (N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S, ∫ w, G J (W w) ∂P := by
  let Ssets : Finset (Finset (Fin N)) := univ.powersetCard S
  have hpart : ∀ w : Ω, G (I w) (W w) =
      ∑ J ∈ Ssets, ({w' | I w' = J} : Set Ω).indicator (fun w' => G J (W w')) w := by
    intro w
    have hmem : I w ∈ Ssets := mem_powersetCard.mpr ⟨subset_univ _, hcard w⟩
    rw [sum_eq_single_of_mem (I w) hmem]
    · simp
    · intro J _ hJ
      simp [Set.indicator_of_notMem, show I w ≠ J from hJ.symm]
  have hms : ∀ J : Finset (Fin N), MeasurableSet {w : Ω | I w = J} :=
    fun J => hIm (measurableSet_singleton J)
  simp_rw [hpart]
  rw [integral_finsetSum Ssets (fun J hJ => (hGint J hJ).indicator (hms J)), mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hInd_J : IndepFun (({w : Ω | I w = J} : Set Ω).indicator (fun _ => (1 : ℝ)))
      (fun w => G J (W w)) P := by
    have h1 : Measurable (({J} : Set (Finset (Fin N))).indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator (measurableSet_singleton J)
    have hfeq : (({J} : Set (Finset (Fin N))).indicator (fun _ => (1 : ℝ))) ∘ I =
        ({w : Ω | I w = J} : Set Ω).indicator (fun _ => (1 : ℝ)) := by
      ext w; by_cases hw : I w = J <;> simp [hw]
    have hcomp := hInd.comp h1 (hGm J)
    rw [hfeq] at hcomp
    exact hcomp
  have hint_ind : Integrable (({w : Ω | I w = J} : Set Ω).indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hms J)
  have heq : (fun w => ({w' | I w' = J} : Set Ω).indicator (fun w' => G J (W w')) w) =
      fun w => ({w' | I w' = J} : Set Ω).indicator (fun _ => (1 : ℝ)) w * G J (W w) := by
    ext w
    by_cases hw : I w = J <;> simp [hw]
  have hmul := hInd_J.integral_mul_eq_mul_integral
    hint_ind.aestronglyMeasurable (hGint J hJ).aestronglyMeasurable
  simp only [Pi.mul_apply] at hmul
  rw [heq, hmul, show (∫ x, ({w : Ω | I w = J} : Set Ω).indicator (fun _ => (1 : ℝ)) x ∂P) =
      P.real {w : Ω | I w = J} from integral_indicator_one (hms J),
    hunif J (mem_powersetCard.mp hJ).2, one_div]

lemma sc7_memLp_of_sq_int {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {f : Ω → E}
    (hm : Measurable f) (hi : Integrable (fun w => ‖f w‖ ^ 2) P) :
    MemLp f 2 P :=
  (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi

lemma sc7_memLp_inner_int {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun w => ⟪f w, g w⟫) P :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => norm_inner_le_norm _ _)

lemma sc7_memLp_of_lip_bound {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → E} {C D : ℝ} (hm : Measurable f) (hg : MemLp g 2 P)
    (hb : ∀ w, ‖f w‖ ≤ C + D * ‖g w‖) :
    MemLp f 2 P :=
  ((memLp_const C).add (hg.norm.const_mul D)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

-- === MODULE: M02_Noise.lean ===
lemma sc7_Y_factor {E Ω T : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace T]
    {N K : ℕ} {X : Ω → E} {Y : Fin N → ℕ → Ω → E} {z : Fin N × Fin K → Ω → T}
    {U : Fin N → E → T → E} {l : ℝ}
    (hUm : ∀ i, Measurable (Function.uncurry (U i)))
    (hpath : scPath X Y z U (fun _ _ => 0) l)
    (i : Fin N) (k : ℕ) (hk : k ≤ K) (j₀ : Fin N × Fin K)
    (hne : ∀ r : Fin K, r.val < k → (i, r) ≠ j₀) :
    ∃ φ : E × (↥((univ : Finset (Fin N × Fin K)).erase j₀) → T) → E,
      Measurable φ ∧ ∀ w, Y i k w = φ (X w, fun q => z q.1 w) := by
  induction k with
  | zero => exact ⟨Prod.fst, measurable_fst, fun w => hpath.1 i w⟩
  | succ k' ih =>
    obtain ⟨φ', hφ'm, hφ'⟩ := ih (by omega) (fun r hr => hne r (by omega))
    let r : Fin K := ⟨k', by omega⟩
    have hr_lt : r.val < k' + 1 := by dsimp [r]; omega
    have hr_mem : (i, r) ∈ (univ : Finset (Fin N × Fin K)).erase j₀ :=
      mem_erase.mpr ⟨hne r hr_lt, mem_univ _⟩
    let φ : E × (↥((univ : Finset (Fin N × Fin K)).erase j₀) → T) → E :=
      fun u => φ' u - l • U i (φ' u) (u.2 ⟨(i, r), hr_mem⟩)
    have hφm : Measurable φ := by
      have harg : Measurable (fun u : E × (↥((univ : Finset (Fin N × Fin K)).erase j₀) → T) =>
          (φ' u, u.2 ⟨(i, r), hr_mem⟩)) :=
        hφ'm.prodMk ((measurable_pi_apply (⟨(i, r), hr_mem⟩ : ↥((univ : Finset (Fin N × Fin K)).erase j₀))).comp
          measurable_snd)
      have hUcomp : Measurable (fun u : E × (↥((univ : Finset (Fin N × Fin K)).erase j₀) → T) =>
          U i (φ' u) (u.2 ⟨(i, r), hr_mem⟩)) :=
        (hUm i).comp harg
      exact hφ'm.sub (hUcomp.const_smul l)
    refine ⟨φ, hφm, fun w => ?_⟩
    have hs := hpath.2 i r w
    simp only [add_zero] at hs
    rw [hs, hφ' w]

lemma sc7_Y_full_factor {E Ω T : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace T]
    {N K : ℕ} {X : Ω → E} {Y : Fin N → ℕ → Ω → E} {z : Fin N × Fin K → Ω → T}
    {U : Fin N → E → T → E} {l : ℝ}
    (hUm : ∀ i, Measurable (Function.uncurry (U i)))
    (hpath : scPath X Y z U (fun _ _ => 0) l)
    (i : Fin N) (k : ℕ) (hk : k ≤ K) :
    ∃ φ : E × (Fin N × Fin K → T) → E,
      Measurable φ ∧ ∀ w, Y i k w = φ (X w, fun j => z j w) := by
  induction k with
  | zero => exact ⟨Prod.fst, measurable_fst, fun w => hpath.1 i w⟩
  | succ k' ih =>
    obtain ⟨φ', hφ'm, hφ'⟩ := ih (by omega)
    let r : Fin K := ⟨k', by omega⟩
    let φ : E × (Fin N × Fin K → T) → E :=
      fun u => φ' u - l • U i (φ' u) (u.2 (i, r))
    have hφm : Measurable φ := by
      have harg : Measurable (fun u : E × (Fin N × Fin K → T) => (φ' u, u.2 (i, r))) :=
        hφ'm.prodMk ((measurable_pi_apply ((i, r) : Fin N × Fin K)).comp measurable_snd)
      have hUcomp : Measurable (fun u : E × (Fin N × Fin K → T) => U i (φ' u) (u.2 (i, r))) :=
        (hUm i).comp harg
      exact hφ'm.sub (hUcomp.const_smul l)
    refine ⟨φ, hφm, fun w => ?_⟩
    have hs := hpath.2 i r w
    simp only [add_zero] at hs
    rw [hs, hφ' w]

lemma sc7_det_gd_factor {E Ω : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {X : Ω → E} {g : E → E} {l : ℝ} (hgm : Measurable g) (k : ℕ) :
    ∃ ψ : E → E, Measurable ψ ∧
      ∀ w, (Nat.recOn k (X w) (fun _ y => y - l • g y)) = ψ (X w) := by
  induction k with
  | zero => exact ⟨id, measurable_id, fun _ => rfl⟩
  | succ k' ih =>
    obtain ⟨ψ', hψ'm, hψ'⟩ := ih
    refine ⟨fun x => ψ' x - l • g (ψ' x),
      hψ'm.sub (((hgm.comp hψ'm)).const_smul l),
      fun w => ?_⟩
    have he := hψ' w
    change (Nat.rec (X w) (fun _ y => y - l • g y) k') - l •
      g (Nat.rec (X w) (fun _ y => y - l • g y) k') = ψ' (X w) - l • g (ψ' (X w))
    rw [show Nat.rec (X w) (fun _ y => y - l • g y) k' = ψ' (X w) from he]

lemma sc7_Y_tel {E Ω T : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N K : ℕ} {X : Ω → E} {Y : Fin N → ℕ → Ω → E} {z : Fin N × Fin K → Ω → T}
    {U : Fin N → E → T → E} {l : ℝ}
    (hpath : scPath X Y z U (fun _ _ => 0) l) (i : Fin N) (w : Ω) :
    Y i K w - X w = -(l • ∑ k : Fin K, U i (Y i k.val w) (z (i, k) w)) := by
  have haux : ∀ n (hn : n ≤ K), Y i n w - X w =
      -(l • ∑ k ∈ range n, (if hk : k < K then U i (Y i k w) (z (i, ⟨k, hk⟩) w) else 0)) := by
    intro n hn
    induction n with
    | zero => simp [hpath.1 i w]
    | succ n' ih =>
      have hn' : n' < K := by omega
      have hs := hpath.2 i ⟨n', hn'⟩ w
      simp only [add_zero] at hs
      rw [sum_range_succ, dite_eq_left hn', smul_add, neg_add, ← ih (by omega), hs]
      abel
  rw [haux K le_rfl, (Fin.sum_univ_eq_sum_range (fun k =>
    if hk : k < K then U i (Y i k w) (z (i, ⟨k, hk⟩) w) else 0) K).symm]
  congr 2
  exact sum_congr rfl fun k _ => by simp [k.isLt]

lemma sc7_noise_avg_bound {E Ω T : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {N K S : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hS : 0 < S) (hSN : S ≤ N)
    {f : Fin N → E → ℝ} {g : Fin N → E → E}
    {U : Fin N → E → T → E} {z : Fin N × Fin K → Ω → T}
    {X : Ω → E} {Y : Fin N → ℕ → Ω → E}
    {β μ σ l p : ℝ}
    (hβ : 0 < β) (hμ : 0 ≤ μ) (hlpos : 0 < l) (hbl : β * l ≤ 2)
    (hsm : scSmooth f g β) (hcv : scConv f g μ)
    (hgm : ∀ i, Measurable (g i)) (_hzm : ∀ j, Measurable (z j))
    (hUm : ∀ i, Measurable (Function.uncurry (U i)))
    (hXm : Measurable X)
    (hpath : scPath X Y z U (fun _ _ => 0) l)
    (hYsub_meas : ∀ i (k : ℕ), k ≤ K → Measurable (Y i k))
    (hYsub_lp : ∀ i (k : ℕ), k ≤ K → MemLp (fun w => Y i k w - X w) 2 P)
    (hgX_lp : ∀ i, MemLp (fun w => g i (X w)) 2 P)
    (hdg_lp : ∀ i (k : Fin K), MemLp (fun w => g i (Y i k.val w) - g i (X w)) 2 P)
    (hξ_lp : ∀ i (k : Fin K), MemLp (fun w => U i (Y i k.val w) (z (i, k) w) - g i (Y i k.val w)) 2 P)
    (hξ_orth : ∀ i (k : Fin K)
      (aFn : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, k)) → T) → E),
      Measurable aFn → MemLp (fun w => aFn (X w, fun q => z q.1 w)) 2 P →
      (∫ w, ⟪aFn (X w, fun q => z q.1 w),
        U i (Y i k.val w) (z (i, k) w) - g i (Y i k.val w)⟫ ∂P) = 0)
    (hξ_var : ∀ i (k : Fin K),
      (∫ w, ‖U i (Y i k.val w) (z (i, k) w) - g i (Y i k.val w)‖ ^ 2 ∂P) ≤ σ ^ 2) :
    let ξ : Fin N → Fin K → Ω → E :=
      fun i k w => U i (Y i k.val w) (z (i, k) w) - g i (Y i k.val w)
    let Bf : Fin N → Ω → E := fun i w => -(l • ∑ k : Fin K, (g i (Y i k.val w) - g i (X w)))
    let Mf : Fin N → Ω → E := fun i w => -(l • ∑ k : Fin K, ξ i k w)
    let t := (K : ℝ) * p * l
    (N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
      (∫ w, (‖(p / (S : ℝ)) • ∑ i ∈ J, (Bf i w + Mf i w)‖ ^ 2 -
        ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2) ∂P) ≤
    t ^ 2 * σ ^ 2 / ((K : ℝ) * (S : ℝ)) := by
  intro ξ Bf Mf t
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let m : Fin N → ℕ → Ω → E := fun i k w => Nat.recOn k (X w) (fun _ y => y - l • g i y)
  have hm_meas : ∀ i k, Measurable (m i k) := fun i k => by
    obtain ⟨ψ, hψm, hψ⟩ := sc7_det_gd_factor (X := X) (g := g i) (l := l) (hgm i) k
    rw [show m i k = ψ ∘ X from funext hψ]
    exact hψm.comp hXm
  have hmsub_lp : ∀ i k, MemLp (fun w => m i k w - X w) 2 P := by
    intro i k
    induction k with
    | zero =>
      have : (fun w => m i 0 w - X w) = fun _ => (0 : E) := by ext w; simp [m]
      rw [this]; exact memLp_const 0
    | succ k' ih =>
      have hstep : (fun w => m i (k' + 1) w - X w) =
          fun w => (m i k' w - X w) - l • ((g i (m i k' w) - g i (X w)) + g i (X w)) := by
        ext w; simp [m]; abel
      have hgdiff : MemLp (fun w => g i (m i k' w) - g i (X w)) 2 P :=
        (ih.norm.const_mul β).mono'
          (((hgm i).comp (hm_meas i k')).sub ((hgm i).comp hXm)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => hsm.2 i (m i k' w) (X w))
      rw [hstep]; exact ih.sub ((hgdiff.add (hgX_lp i)).const_smul l)
  let Wtr : Fin N → ℕ → Ω → E := fun i k w => Y i k w - m i k w
  have hWtr_lp : ∀ i k, k ≤ K → MemLp (Wtr i k) 2 P := fun i k hk => by
    have : Wtr i k = fun w => (Y i k w - X w) - (m i k w - X w) := by ext w; simp [Wtr]
    rw [this]; exact (hYsub_lp i k hk).sub (hmsub_lp i k)
  have hWtr_bd : ∀ i, (∫ w, ‖Wtr i K w‖ ^ 2 ∂P) ≤ (K : ℝ) * l ^ 2 * σ ^ 2 := by
    intro i
    have hstep : ∀ k (hk : k < K),
        (∫ w, ‖Wtr i (k + 1) w‖ ^ 2 ∂P) ≤ (∫ w, ‖Wtr i k w‖ ^ 2 ∂P) + l ^ 2 * σ ^ 2 := by
      intro k hk
      let kf : Fin K := ⟨k, hk⟩
      let A : Ω → E := fun w => Wtr i k w - l • (g i (Y i k w) - g i (m i k w))
      have hA_lp : MemLp A 2 P := by
        have hgdiff : MemLp (fun w => g i (Y i k w) - g i (m i k w)) 2 P :=
          ((hWtr_lp i k hk.le).norm.const_mul β).mono'
            (((hgm i).comp (hYsub_meas i k hk.le)).sub
              ((hgm i).comp (hm_meas i k))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun w => hsm.2 i (Y i k w) (m i k w))
        exact (hWtr_lp i k hk.le).sub (hgdiff.const_smul l)
      obtain ⟨yFn, hyFnm, hyFn⟩ := sc7_Y_factor hUm hpath i k hk.le (i, kf) (fun r hr heq => by
        have hval : r.val = k := congrArg Fin.val (Prod.mk.inj heq).2
        omega)
      obtain ⟨mFn, hmFnm, hmFn⟩ := sc7_det_gd_factor (X := X) (g := g i) (l := l) (hgm i) k
      let aFn : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, kf)) → T) → E :=
        fun u => (yFn u - mFn u.1) - l • (g i (yFn u) - g i (mFn u.1))
      have haFnm : Measurable aFn :=
        (hyFnm.sub (hmFnm.comp measurable_fst)).sub
          ((((hgm i).comp hyFnm).sub ((hgm i).comp (hmFnm.comp measurable_fst))).const_smul l)
      have haFn_eq : ∀ w, A w = aFn (X w, fun q => z q.1 w) := fun w => by
        simp [A, aFn, Wtr, hyFn w, m, hmFn w]
      have hWnext : ∀ w, Wtr i (k + 1) w = A w - l • ξ i kf w := by
        intro w
        have hs := hpath.2 i kf w; simp only [add_zero] at hs
        simp only [Wtr, A, ξ, m, hs, kf, smul_sub]; abel
      have hexp : ∀ w, ‖Wtr i (k + 1) w‖ ^ 2 =
          ‖A w‖ ^ 2 - 2 * l * ⟪A w, ξ i kf w⟫ + l ^ 2 * ‖ξ i kf w‖ ^ 2 := by
        intro w
        rw [hWnext w, norm_sub_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg hlpos.le, mul_pow]; ring
      have hA_le : ∀ w, ‖A w‖ ^ 2 ≤ ‖Wtr i k w‖ ^ 2 := by
        intro w
        have hc := sc7_cocoercive_of_smooth_conv hβ hμ (hsm.1 i) (hsm.2 i) (hcv i)
          (Y i k w) (m i k w)
        have h1 : ‖A w‖ ^ 2 = ‖Wtr i k w‖ ^ 2 -
            2 * l * ⟪g i (Y i k w) - g i (m i k w), Y i k w - m i k w⟫ +
            l ^ 2 * ‖g i (Y i k w) - g i (m i k w)‖ ^ 2 := by
          simp only [A, Wtr, norm_sub_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg hlpos.le, mul_pow, real_inner_comm (Y i k w - m i k w)]; ring
        rw [h1]
        have hle2β : l ≤ 2 * β⁻¹ := by
          calc l = β⁻¹ * (β * l) := by field_simp [hβ.ne']
            _ ≤ β⁻¹ * 2 := mul_le_mul_of_nonneg_left hbl (inv_nonneg.mpr hβ.le)
            _ = 2 * β⁻¹ := by ring
        have h2 : l ^ 2 * ‖g i (Y i k w) - g i (m i k w)‖ ^ 2 ≤
            2 * l * (β⁻¹ * ‖g i (Y i k w) - g i (m i k w)‖ ^ 2) := by
          calc l ^ 2 * ‖g i (Y i k w) - g i (m i k w)‖ ^ 2
              = (l * l) * ‖g i (Y i k w) - g i (m i k w)‖ ^ 2 := by ring
            _ ≤ (l * (2 * β⁻¹)) * ‖g i (Y i k w) - g i (m i k w)‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2β hlpos.le) (sq_nonneg _)
            _ = 2 * l * (β⁻¹ * ‖g i (Y i k w) - g i (m i k w)‖ ^ 2) := by ring
        nlinarith
      have horth : (∫ w, ⟪A w, ξ i kf w⟫ ∂P) = 0 := by
        simpa [← haFn_eq] using hξ_orth i kf aFn haFnm (by simpa [← haFn_eq] using hA_lp)
      have hvar := hξ_var i kf
      simp_rw [hexp]
      have hi_A : Integrable (fun w => ‖A w‖ ^ 2) P := hA_lp.norm.integrable_sq
      have hi_c : Integrable (fun w => 2 * l * ⟪A w, ξ i kf w⟫) P :=
        (sc7_memLp_inner_int hA_lp (hξ_lp i kf)).const_mul (2 * l)
      have hi_sub : Integrable (fun w => ‖A w‖ ^ 2 - 2 * l * ⟪A w, ξ i kf w⟫) P := hi_A.sub hi_c
      have hi_ξ : Integrable (fun w => l ^ 2 * ‖ξ i kf w‖ ^ 2) P :=
        (hξ_lp i kf).norm.integrable_sq.const_mul (l ^ 2)
      rw [integral_add hi_sub hi_ξ, integral_sub hi_A hi_c,
          integral_const_mul, integral_const_mul, horth, mul_zero, sub_zero]
      have hmonoA := integral_mono hi_A (hWtr_lp i k hk.le).norm.integrable_sq hA_le
      nlinarith [sq_nonneg l]
    have hind : ∀ n (hn : n ≤ K), (∫ w, ‖Wtr i n w‖ ^ 2 ∂P) ≤ (n : ℝ) * l ^ 2 * σ ^ 2 := by
      intro n hn
      induction n with
      | zero => simp [Wtr, m, hpath.1 i]
      | succ n' ih =>
        have h1 := hstep n' (by omega); have h2 := ih (by omega)
        push_cast; linarith
    exact hind K le_rfl
  let rf : Fin N → Ω → E := fun i w => -(l • ∑ k : Fin K, (g i (m i k.val w) - g i (X w)))
  have hBf_lp : ∀ i, MemLp (Bf i) 2 P := fun i =>
    ((memLp_finsetSum univ fun k _ => hdg_lp i k).const_smul l).neg
  have hMf_lp : ∀ i, MemLp (Mf i) 2 P := fun i =>
    ((memLp_finsetSum univ fun k _ => hξ_lp i k).const_smul l).neg
  have hrf_factor : ∀ i, ∃ ψ : E → E, Measurable ψ ∧ ∀ w, rf i w = ψ (X w) := by
    intro i
    choose ψs hψsm hψs using fun k : Fin K =>
      sc7_det_gd_factor (X := X) (g := g i) (l := l) (hgm i) k.val
    exact ⟨fun x => -(l • ∑ k : Fin K, (g i (ψs k x) - g i x)),
      ((Finset.measurable_sum univ fun k _ =>
        ((hgm i).comp (hψsm k)).sub (hgm i)).const_smul l).neg,
      fun w => by simp [rf, m, hψs]⟩
  have hrf_lp : ∀ i, MemLp (rf i) 2 P := fun i =>
    ((memLp_finsetSum univ (f := fun (k : Fin K) w => g i (m i k.val w) - g i (X w)) fun k _ =>
      ((hmsub_lp i k.val).norm.const_mul β).mono'
        (((hgm i).comp (hm_meas i k.val)).sub ((hgm i).comp hXm)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => hsm.2 i (m i k.val w) (X w))).const_smul l).neg
  have hW_eq_DM : ∀ i w, Wtr i K w = (Bf i w - rf i w) + Mf i w := by
    intro i w
    have haux : ∀ n (hn : n ≤ K), Wtr i n w =
        -(l • ∑ k ∈ range n, ((g i (Y i k w) - g i (m i k w)) +
          if hk : k < K then ξ i ⟨k, hk⟩ w else 0)) := by
      intro n hn
      induction n with
      | zero => simp [Wtr, m, hpath.1 i w]
      | succ n' ih =>
        have hn' : n' < K := by omega
        have hs := hpath.2 i ⟨n', hn'⟩ w; simp only [add_zero] at hs
        rw [sum_range_succ, dite_eq_left hn', smul_add, neg_add, ← ih (by omega)]
        simp only [Wtr, m, ξ, hs, smul_add, smul_sub]; abel
    rw [haux K le_rfl, ← Fin.sum_univ_eq_sum_range]
    simp only [Bf, rf, Mf, Fin.isLt, ↓reduceDIte, sum_add_distrib, smul_add]
    have hsub_eq : ∑ k : Fin K, (g i (Y i k.val w) - g i (m i k.val w)) =
        ∑ k : Fin K, (g i (Y i k.val w) - g i (X w)) -
        ∑ k : Fin K, (g i (m i k.val w) - g i (X w)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by abel
    rw [hsub_eq, smul_sub]; abel
  have hdiag_noise : ∀ i,
      (∫ w, (‖Bf i w + Mf i w‖ ^ 2 - ‖Bf i w‖ ^ 2) ∂P) ≤ (K : ℝ) * l ^ 2 * σ ^ 2 := by
    intro i
    obtain ⟨ψ, hψm, hψ⟩ := hrf_factor i
    have hpt : ∀ w, ‖Bf i w + Mf i w‖ ^ 2 - ‖Bf i w‖ ^ 2 ≤
        2 * ⟪rf i w, Mf i w⟫ + ‖Wtr i K w‖ ^ 2 := by
      intro w
      have he : Bf i w + Mf i w = rf i w + Wtr i K w := by rw [hW_eq_DM i w]; abel
      have hd : Bf i w = rf i w + (Bf i w - rf i w) := by abel
      rw [he, hW_eq_DM i w]
      conv_lhs => rhs; rw [hd]
      rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, inner_add_right]
      linarith [sq_nonneg ‖Bf i w - rf i w‖]
    have hrm0 : (∫ w, ⟪rf i w, Mf i w⟫ ∂P) = 0 := by
      have heq : (fun w => ⟪rf i w, Mf i w⟫) = fun w => -l * ∑ k : Fin K, ⟪rf i w, ξ i k w⟫ := by
        ext w; simp [Mf, inner_neg_right, inner_smul_right, inner_sum]
      rw [heq, integral_const_mul, integral_finsetSum univ fun k _ =>
        sc7_memLp_inner_int (hrf_lp i) (hξ_lp i k)]
      have hz : ∀ k : Fin K, (∫ w, ⟪rf i w, ξ i k w⟫ ∂P) = 0 := fun k => by
        simpa [← hψ] using hξ_orth i k (fun u => ψ u.1) (hψm.comp measurable_fst)
          (by simpa [← hψ] using hrf_lp i)
      exact mul_eq_zero_of_right _ (sum_eq_zero fun k _ => hz k)
    have hi1 := ((hBf_lp i).add (hMf_lp i)).norm.integrable_sq.sub (hBf_lp i).norm.integrable_sq
    have hi2 := ((sc7_memLp_inner_int (hrf_lp i) (hMf_lp i)).const_mul 2).add
      (hWtr_lp i K le_rfl).norm.integrable_sq
    calc (∫ w, (‖Bf i w + Mf i w‖ ^ 2 - ‖Bf i w‖ ^ 2) ∂P)
        ≤ ∫ w, (2 * ⟪rf i w, Mf i w⟫ + ‖Wtr i K w‖ ^ 2) ∂P := integral_mono hi1 hi2 hpt
      _ = 2 * (∫ w, ⟪rf i w, Mf i w⟫ ∂P) + ∫ w, ‖Wtr i K w‖ ^ 2 ∂P := by
          rw [integral_add ((sc7_memLp_inner_int (hrf_lp i) (hMf_lp i)).const_mul 2)
            (hWtr_lp i K le_rfl).norm.integrable_sq, integral_const_mul]
      _ = ∫ w, ‖Wtr i K w‖ ^ 2 ∂P := by rw [hrm0, mul_zero, zero_add]
      _ ≤ (K : ℝ) * l ^ 2 * σ ^ 2 := hWtr_bd i
  have hcross_BM : ∀ i j, i ≠ j → (∫ w, ⟪Bf j w, Mf i w⟫ ∂P) = 0 := by
    intro i j hij
    have heq : (fun w => ⟪Bf j w, Mf i w⟫) = fun w => -l * ∑ k : Fin K, ⟪Bf j w, ξ i k w⟫ := by
      ext w; simp [Mf, inner_neg_right, inner_smul_right, inner_sum]
    rw [heq, integral_const_mul, integral_finsetSum univ fun k _ =>
      sc7_memLp_inner_int (hBf_lp j) (hξ_lp i k)]
    have hz : ∀ k : Fin K, (∫ w, ⟪Bf j w, ξ i k w⟫ ∂P) = 0 := fun k => by
      choose yfns hyfnsm hyfns using fun r : Fin K =>
        sc7_Y_factor hUm hpath j r.val r.isLt.le (i, k) (fun _ _ heq' => hij (Prod.mk.inj heq').1.symm)
      let bFn : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, k)) → T) → E :=
        fun u => -(l • ∑ r : Fin K, (g j (yfns r u) - g j u.1))
      have hbFnm : Measurable bFn :=
        ((Finset.measurable_sum univ fun r _ =>
          ((hgm j).comp (hyfnsm r)).sub ((hgm j).comp measurable_fst)).const_smul l).neg
      have hbFn_eq : ∀ w, Bf j w = bFn (X w, fun q => z q.1 w) := fun w => by
        simp [Bf, bFn, hyfns]
      simpa [← hbFn_eq] using hξ_orth i k bFn hbFnm (by simpa [← hbFn_eq] using hBf_lp j)
    exact mul_eq_zero_of_right _ (sum_eq_zero fun k _ => hz k)
  have hcross_MM : ∀ i j, i ≠ j → (∫ w, ⟪Mf j w, Mf i w⟫ ∂P) = 0 := by
    intro i j hij
    have heq : (fun w => ⟪Mf j w, Mf i w⟫) = fun w => -l * ∑ k : Fin K, ⟪Mf j w, ξ i k w⟫ := by
      ext w; simp [Mf, inner_neg_right, inner_smul_right, inner_sum]
    rw [heq, integral_const_mul, integral_finsetSum univ fun k _ =>
      sc7_memLp_inner_int (hMf_lp j) (hξ_lp i k)]
    have hz : ∀ k : Fin K, (∫ w, ⟪Mf j w, ξ i k w⟫ ∂P) = 0 := fun k => by
      choose yfns hyfnsm hyfns using fun r : Fin K =>
        sc7_Y_factor hUm hpath j r.val r.isLt.le (i, k) (fun _ _ heq' => hij (Prod.mk.inj heq').1.symm)
      have hmem_jr : ∀ r : Fin K, (j, r) ∈ (univ : Finset (Fin N × Fin K)).erase (i, k) := fun r =>
        mem_erase.mpr ⟨fun heq' => hij (Prod.mk.inj heq').1.symm, mem_univ _⟩
      let mFn : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, k)) → T) → E :=
        fun u => -(l • ∑ r : Fin K, (U j (yfns r u) (u.2 ⟨(j, r), hmem_jr r⟩) - g j (yfns r u)))
      have hmFnm : Measurable mFn := by
        have hterm : ∀ r : Fin K, Measurable (fun u : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, k)) → T) =>
            U j (yfns r u) (u.2 ⟨(j, r), hmem_jr r⟩) - g j (yfns r u)) := fun r => by
          have harg : Measurable (fun u : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, k)) → T) =>
              (yfns r u, u.2 ⟨(j, r), hmem_jr r⟩)) :=
            (hyfnsm r).prodMk
              ((measurable_pi_apply (⟨(j, r), hmem_jr r⟩ : ↥((univ : Finset (Fin N × Fin K)).erase (i, k)))).comp
                measurable_snd)
          have hUcomp : Measurable (fun u : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, k)) → T) =>
              U j (yfns r u) (u.2 ⟨(j, r), hmem_jr r⟩)) :=
            (hUm j).comp harg
          exact hUcomp.sub ((hgm j).comp (hyfnsm r))
        exact ((Finset.measurable_sum univ fun r _ => hterm r).const_smul l).neg
      have hmFn_eq : ∀ w, Mf j w = mFn (X w, fun q => z q.1 w) := fun w => by
        simp [Mf, mFn, ξ, hyfns]
      simpa [← hmFn_eq] using hξ_orth i k mFn hmFnm (by simpa [← hmFn_eq] using hMf_lp j)
    exact mul_eq_zero_of_right _ (sum_eq_zero fun k _ => hz k)
  have hperJ : ∀ J : Finset (Fin N),
      (∫ w, (‖(p / (S : ℝ)) • ∑ i ∈ J, (Bf i w + Mf i w)‖ ^ 2 -
        ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2) ∂P) =
      (p / (S : ℝ)) ^ 2 * ∑ i ∈ J, (∫ w, (‖Bf i w + Mf i w‖ ^ 2 - ‖Bf i w‖ ^ 2) ∂P) := by
    intro J
    have hpt : ∀ w,
        ‖(p / (S : ℝ)) • ∑ i ∈ J, (Bf i w + Mf i w)‖ ^ 2 -
          ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 =
        (p / (S : ℝ)) ^ 2 *
          ((∑ i ∈ J, (‖Bf i w + Mf i w‖ ^ 2 - ‖Bf i w‖ ^ 2)) +
            ∑ i ∈ J, ∑ j ∈ J, (if i = j then 0 else
              (⟪Bf i w, Mf j w⟫ + ⟪Mf i w, Bf j w⟫ + ⟪Mf i w, Mf j w⟫))) := by
      intro w
      rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_sub]
      congr 1
      have hexp : ∀ u : Fin N → E, ‖∑ i ∈ J, u i‖ ^ 2 =
          (∑ i ∈ J, ‖u i‖ ^ 2) + ∑ i ∈ J, ∑ j ∈ J, (if i = j then 0 else ⟪u i, u j⟫) := by
        intro u
        rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_erase_add _ _ hi]
        have hrest : ∑ j ∈ J.erase i, ⟪u i, u j⟫ =
            ∑ j ∈ J, (if i = j then 0 else ⟪u i, u j⟫) := by
          rw [← sum_erase_add _ _ hi]; simp only [↓reduceIte, add_zero]
          exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1.symm]
        rw [hrest, real_inner_self_eq_norm_sq, add_comm]
      rw [hexp (fun i => Bf i w + Mf i w), hexp (fun i => Bf i w),
        add_sub_add_comm, ← sum_sub_distrib]
      congr 1; simp_rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, inner_add_left, inner_add_right]; ring
    simp_rw [hpt]
    have hi_d : ∀ i ∈ J, Integrable (fun w => ‖Bf i w + Mf i w‖ ^ 2 - ‖Bf i w‖ ^ 2) P :=
      fun i _ => ((hBf_lp i).add (hMf_lp i)).norm.integrable_sq.sub (hBf_lp i).norm.integrable_sq
    have hi_o : ∀ i j, Integrable (fun w =>
        if i = j then (0 : ℝ) else ⟪Bf i w, Mf j w⟫ + ⟪Mf i w, Bf j w⟫ + ⟪Mf i w, Mf j w⟫) P := by
      intro i j; by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        exact ((sc7_memLp_inner_int (hBf_lp i) (hMf_lp j)).add
          (sc7_memLp_inner_int (hMf_lp i) (hBf_lp j))).add
          (sc7_memLp_inner_int (hMf_lp i) (hMf_lp j))
    rw [integral_const_mul, integral_add (integrable_finsetSum J hi_d)
          (integrable_finsetSum J fun i _ => integrable_finsetSum J fun j _ => hi_o i j),
        integral_finsetSum J hi_d,
        integral_finsetSum J fun i _ => integrable_finsetSum J fun j _ => hi_o i j]
    have ho0 : ∑ i ∈ J, (∫ w, ∑ j ∈ J,
        (if i = j then (0 : ℝ) else ⟪Bf i w, Mf j w⟫ + ⟪Mf i w, Bf j w⟫ + ⟪Mf i w, Mf j w⟫) ∂P) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum J fun j _ => hi_o i j]
      refine sum_eq_zero fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        have hi1 : Integrable (fun w => ⟪Bf i w, Mf j w⟫) P := sc7_memLp_inner_int (hBf_lp i) (hMf_lp j)
        have hi2 : Integrable (fun w => ⟪Mf i w, Bf j w⟫) P := sc7_memLp_inner_int (hMf_lp i) (hBf_lp j)
        have hi3 : Integrable (fun w => ⟪Mf i w, Mf j w⟫) P := sc7_memLp_inner_int (hMf_lp i) (hMf_lp j)
        have hi12 : Integrable (fun w => ⟪Bf i w, Mf j w⟫ + ⟪Mf i w, Bf j w⟫) P := hi1.add hi2
        rw [integral_add hi12 hi3, integral_add hi1 hi2,
            hcross_BM j i (Ne.symm hij),
            show (∫ w, ⟪Mf i w, Bf j w⟫ ∂P) = ∫ w, ⟪Bf j w, Mf i w⟫ ∂P from
              integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_comm _ _),
            hcross_BM i j hij, hcross_MM j i (Ne.symm hij)]
        ring
    rw [ho0, add_zero]
  simp_rw [hperJ, ← mul_sum]
  rw [mul_left_comm (N.choose S : ℝ)⁻¹ ((p / (S : ℝ)) ^ 2),
    sc7_sum_powersetCard_elem hN hS hSN]
  have hsum_le : ∑ i : Fin N, (∫ w, (‖Bf i w + Mf i w‖ ^ 2 - ‖Bf i w‖ ^ 2) ∂P) ≤
      (N : ℝ) * ((K : ℝ) * l ^ 2 * σ ^ 2) :=
    (sum_le_sum fun i _ => hdiag_noise i).trans (by simp [sum_const, nsmul_eq_mul])
  calc (p / (S : ℝ)) ^ 2 * ((S : ℝ) / (N : ℝ) *
          ∑ i : Fin N, (∫ w, (‖Bf i w + Mf i w‖ ^ 2 - ‖Bf i w‖ ^ 2) ∂P))
      ≤ (p / (S : ℝ)) ^ 2 * ((S : ℝ) / (N : ℝ) * ((N : ℝ) * ((K : ℝ) * l ^ 2 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          (sq_nonneg _)
    _ = t ^ 2 * σ ^ 2 / ((K : ℝ) * (S : ℝ)) := by dsimp [t]; field_simp [hSr, hNr, hKr]

lemma sc7_B_avg_bound {E Ω : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N K S : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hS : 0 < S) (hSN : S ≤ N)
    {g : Fin N → E → E} {X : Ω → E} {Y : Fin N → ℕ → Ω → E}
    {β l p : ℝ}
    (hβ : 0 < β) (hlpos : 0 < l) (hp : 0 < p) (hβt_le : β * ((K : ℝ) * p * l) ≤ 1 / 16)
    (hlip : ∀ i x y, ‖g i x - g i y‖ ≤ β * ‖x - y‖)
    (hYsub_lp : ∀ i (k : ℕ), k ≤ K → MemLp (fun w => Y i k w - X w) 2 P)
    (hdg_lp : ∀ i (k : Fin K), MemLp (fun w => g i (Y i k.val w) - g i (X w)) 2 P) :
    let Bf : Fin N → Ω → E := fun i w => -(l • ∑ k : Fin K, (g i (Y i k.val w) - g i (X w)))
    let t := (K : ℝ) * p * l
    let drift' := scAvg (fun k : Fin K => scAvg (fun i : Fin N => ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P))
    (N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
      (∫ w, 3 * ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 ∂P) ≤ β * t * drift' := by
  intro Bf t drift'
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have htpos : 0 < t := by dsimp [t]; positivity
  have hdrift'_nn : 0 ≤ drift' :=
    sc7_avg_nonneg fun _ => sc7_avg_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hBf_lp : ∀ i, MemLp (Bf i) 2 P := fun i =>
    ((memLp_finsetSum univ fun k _ => hdg_lp i k).const_smul l).neg
  have hi_sq : ∀ i (k : Fin K), Integrable (fun w => ‖Y i k.val w - X w‖ ^ 2) P :=
    fun i k => (hYsub_lp i k.val k.isLt.le).norm.integrable_sq
  have hi_sq_i : ∀ i : Fin N, Integrable (fun w => ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2) P :=
    fun i => integrable_finsetSum univ fun k _ => hi_sq i k
  have hperJ : ∀ J ∈ (univ : Finset (Fin N)).powersetCard S,
      (∫ w, 3 * ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 ∂P) ≤
      3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ)) *
        ∑ i ∈ J, ∑ k : Fin K, (∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P) := by
    intro J hJ
    have hJcard : J.card = S := (mem_powersetCard.mp hJ).2
    have hpt : ∀ w, 3 * ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 ≤
        3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ)) *
          ∑ i ∈ J, ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2 := by
      intro w
      have hcs1 : ‖∑ i ∈ J, ∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖ ^ 2 ≤
          (S : ℝ) * ∑ i ∈ J, ‖∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sum_le J (fun i => ∑ k : Fin K, (g i (Y i k.val w) - g i (X w)))) 2
        have h2 := sq_sum_le_card_mul_sum_sq (s := J)
          (f := fun i => ‖∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖)
        rw [hJcard] at h2; exact h1.trans h2
      have hcs2 : ∀ i ∈ J, ‖∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖ ^ 2 ≤
          (K : ℝ) * ∑ k : Fin K, β ^ 2 * ‖Y i k.val w - X w‖ ^ 2 := by
        intro i _
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sum_le univ (fun k : Fin K => g i (Y i k.val w) - g i (X w))) 2
        have h2 := sq_sum_le_card_mul_sum_sq (s := univ)
          (f := fun k : Fin K => ‖g i (Y i k.val w) - g i (X w)‖)
        simp only [card_univ, Fintype.card_fin] at h2
        refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hKpos.le))
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hlip i (Y i k.val w) (X w)) 2
      have hsum_le : ‖∑ i ∈ J, ∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖ ^ 2 ≤
          (S : ℝ) * (K : ℝ) * β ^ 2 * ∑ i ∈ J, ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2 := by
        calc ‖∑ i ∈ J, ∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖ ^ 2
            ≤ (S : ℝ) * ∑ i ∈ J, ((K : ℝ) * ∑ k : Fin K, β ^ 2 * ‖Y i k.val w - X w‖ ^ 2) :=
              hcs1.trans (mul_le_mul_of_nonneg_left (sum_le_sum hcs2) hSpos.le)
          _ = (S : ℝ) * (K : ℝ) * β ^ 2 * ∑ i ∈ J, ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2 := by
              simp_rw [← mul_sum]; ring
      have hnorm : ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 =
          (p * l / (S : ℝ)) ^ 2 * ‖∑ i ∈ J, ∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖ ^ 2 := by
        simp only [Bf, sum_neg_distrib, ← smul_sum, smul_neg, norm_neg, norm_smul,
          Real.norm_of_nonneg (show 0 ≤ p / (S : ℝ) by positivity),
          Real.norm_of_nonneg hlpos.le]; ring
      have hceq : 3 * (p * l / (S : ℝ)) ^ 2 * ((S : ℝ) * (K : ℝ) * β ^ 2) =
          3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ)) := by dsimp [t]; field_simp [hSr, hKr]
      rw [hnorm]
      calc 3 * ((p * l / (S : ℝ)) ^ 2 * ‖∑ i ∈ J, ∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖ ^ 2)
          = 3 * (p * l / (S : ℝ)) ^ 2 * ‖∑ i ∈ J, ∑ k : Fin K, (g i (Y i k.val w) - g i (X w))‖ ^ 2 := by ring
        _ ≤ 3 * (p * l / (S : ℝ)) ^ 2 *
              ((S : ℝ) * (K : ℝ) * β ^ 2 * ∑ i ∈ J, ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (3 * (p * l / (S : ℝ)) ^ 2 * ((S : ℝ) * (K : ℝ) * β ^ 2)) *
              ∑ i ∈ J, ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2 := by ring
        _ = 3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ)) *
              ∑ i ∈ J, ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2 := by rw [hceq]
    have hLHS_i : Integrable (fun w => 3 * ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2) P :=
      ((memLp_finsetSum J fun i _ => hBf_lp i).const_smul (p / (S : ℝ))).norm.integrable_sq.const_mul 3
    have hRHS_i : Integrable (fun w => 3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ)) *
        ∑ i ∈ J, ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2) P :=
      (integrable_finsetSum J fun i _ => hi_sq_i i).const_mul _
    have h1 := integral_mono hLHS_i hRHS_i hpt
    rw [integral_const_mul (3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ))),
      integral_finsetSum J fun i _ => hi_sq_i i] at h1
    have h2 : ∑ i ∈ J, (∫ w, ∑ k : Fin K, ‖Y i k.val w - X w‖ ^ 2 ∂P) =
        ∑ i ∈ J, ∑ k : Fin K, ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P :=
      sum_congr rfl fun i _ => integral_finsetSum univ fun k _ => hi_sq i k
    rw [h2] at h1; exact h1
  calc (N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
        (∫ w, 3 * ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 ∂P)
      ≤ (N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
          (3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ)) *
            ∑ i ∈ J, ∑ k : Fin K, ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hperJ) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ)) *
          ((N.choose S : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin N)).powersetCard S,
            ∑ i ∈ J, ∑ k : Fin K, ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P) := by rw [← mul_sum]; ring
    _ = 3 * β ^ 2 * t ^ 2 * drift' := by
        rw [sc7_sum_powersetCard_elem hN hS hSN]
        have hdeq : ((K : ℝ) * (N : ℝ))⁻¹ *
            ∑ i : Fin N, ∑ k : Fin K, ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P = drift' := by
          rw [show drift' = scAvg (fun i : Fin N => scAvg (fun k : Fin K =>
              ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P)) from (sc7_avg_sum_comm _).symm]
          simp only [scAvg, smul_eq_mul, ← mul_sum]; ring
        rw [show 3 * β ^ 2 * t ^ 2 / ((K : ℝ) * (S : ℝ)) *
            ((S : ℝ) / (N : ℝ) * ∑ i : Fin N, ∑ k : Fin K, ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P) =
            3 * β ^ 2 * t ^ 2 * (((K : ℝ) * (N : ℝ))⁻¹ *
              ∑ i : Fin N, ∑ k : Fin K, ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P) by
          field_simp [hSr, hNr, hKr], hdeq]
    _ ≤ β * t * drift' := by
        have h3bt : 3 * β ^ 2 * t ^ 2 ≤ β * t := by
          have h1 : β * t ≤ 1 / 16 := hβt_le
          calc 3 * β ^ 2 * t ^ 2 = (3 * (β * t)) * (β * t) := by ring
            _ ≤ 1 * (β * t) := mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
            _ = β * t := one_mul _
        exact mul_le_mul_of_nonneg_right h3bt hdrift'_nn

-- === MODULE: M03_Main.lean ===
theorem solution : Audit.A4079.claim_7 := by
  intro E _ _ _ _ _ Ω T _ _ P _ N K hN hK f g L U z X Y a G B β μ σ l p
    hG hB hβ hμ hσ hp hlpos hl hsm hcv hbgd hmin hnoise hUm hXm hXz hpath hY hfX
    S I hS hSN hIm hIcard hIunif hIind X' hXint hX'int t drift
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have htpos : 0 < t := by dsimp [t]; positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hBfact : 8 * (1 + B ^ 2) * β * t ≤ 1 := by
    have hdenom : 0 < (1 + B ^ 2) * 8 * β * (K : ℝ) * p := by positivity
    have h1 := (le_div_iff₀ hdenom).mp hl
    dsimp [t]; linarith
  have hβt_le : β * t ≤ 1 / 16 := by
    have h1B : (2 : ℝ) ≤ 1 + B ^ 2 := by nlinarith
    nlinarith
  by_cases hsub : ∀ e : E, e = 0
  · have hXa : ∀ w, X w = a := fun w => by rw [hsub (X w), hsub a]
    have hX'a : ∀ w, X' w = a := fun w => by rw [hsub (X' w), hsub a]
    have hYa : ∀ i k w, Y i k w = X w := fun i k w => by rw [hsub (Y i k w), hsub (X w)]
    simp only [hXa, hX'a, hYa, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero,
      mul_zero, drift, integral_const, probReal_univ, smul_eq_mul, one_mul, scAvg, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hSNle : (S : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hSN)
    have hterm1 : 0 ≤ t ^ 2 * σ ^ 2 / ((K : ℝ) * (S : ℝ)) := by positivity
    have hterm2 : 0 ≤ (1 - (S : ℝ) / (N : ℝ)) * (4 * t ^ 2 / (S : ℝ)) * G ^ 2 := by
      have : 0 ≤ 1 - (S : ℝ) / (N : ℝ) := by linarith
      positivity
    linarith
  push Not at hsub
  have hμβ : μ ≤ β := sc7_mu_le_beta (hsm.1 ⟨0, hN⟩) (hsm.2 ⟨0, hN⟩) (hcv ⟨0, hN⟩) hsub
  let F : E → ℝ := fun x => scAvg (fun i => f i x)
  let Gavg : E → E := fun x => scAvg (fun i => g i x)
  have hFgrad : ∀ x, HasGradientAt F (Gavg x) x := fun x => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt (fun y => ∑ i : Fin N, f i y)
        (∑ i : Fin N, InnerProductSpace.toDual ℝ E (g i x)) x :=
      HasFDerivAt.fun_sum fun i _ => (hsm.1 i x).hasFDerivAt
    have hmul : HasFDerivAt (fun y => (N : ℝ)⁻¹ * ∑ i : Fin N, f i y)
        ((N : ℝ)⁻¹ • ∑ i : Fin N, InnerProductSpace.toDual ℝ E (g i x)) x :=
      hsum.const_mul (N : ℝ)⁻¹
    exact hmul.congr_fderiv (by
      ext w; simp [Gavg, scAvg, map_smul, map_sum, InnerProductSpace.toDual_apply_apply])
  have hFlip : ∀ x y, ‖Gavg x - Gavg y‖ ≤ β * ‖x - y‖ := fun x y => by
    calc ‖Gavg x - Gavg y‖
        = ‖(N : ℝ)⁻¹ • ∑ i : Fin N, (g i x - g i y)‖ := by
          simp [Gavg, scAvg, sum_sub_distrib, smul_sub]
      _ = (N : ℝ)⁻¹ * ‖∑ i : Fin N, (g i x - g i y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i x - g i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, β * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsm.2 i x y) (inv_nonneg.mpr hNpos.le)
      _ = β * ‖x - y‖ := by simp [sum_const, nsmul_eq_mul, hNr]
  have hGavg_sq : ∀ x, ‖Gavg x‖ ^ 2 ≤ 2 * β * (F x - F a) :=
    sc7_grad_sq_le_two_beta hβ hFgrad hFlip hmin
  have hbgd_all : ∀ x, scAvg (fun i => ‖g i x‖ ^ 2) ≤ G ^ 2 + 2 * β * B ^ 2 * (F x - F a) := by
    intro x
    rcases hbgd with h1 | h2
    · linarith [h1 x, mul_le_mul_of_nonneg_left (hGavg_sq x) (sq_nonneg B)]
    · exact h2 x
  have hF_nn : ∀ x, 0 ≤ F x - F a := fun x => sub_nonneg.mpr (hmin x)
  have hFint_nn : 0 ≤ (∫ w, F (X w) ∂P) - F a := by
    have he : (∫ w, (F (X w) - F a) ∂P) = (∫ w, F (X w) ∂P) - F a := by
      rw [integral_sub hfX (integrable_const (F a)), integral_const]
      simp [probReal_univ, F]
    rw [← he]; exact integral_nonneg fun w => hF_nn (X w)
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal β) fun x y => by
      simpa [dist_eq_norm, Real.coe_toNNReal β hβ.le] using hsm.2 i x y).continuous.measurable
  have hzm : ∀ j, Measurable (z j) := hnoise.2.1
  have hX_lp : MemLp (fun w => X w - a) 2 P :=
    sc7_memLp_of_sq_int (hXm.sub measurable_const) hXint
  have hYsub_meas : ∀ i (k : ℕ), k ≤ K → Measurable (Y i k) := fun i k hk => by
    cases k with
    | zero => rw [show Y i 0 = X from funext (hpath.1 i)]; exact hXm
    | succ k' => exact (hY i ⟨k', by omega⟩).1
  have hYsub_lp : ∀ i (k : ℕ), k ≤ K → MemLp (fun w => Y i k w - X w) 2 P := fun i k hk => by
    cases k with
    | zero =>
      have : (fun w => Y i 0 w - X w) = fun _ => (0 : E) := by ext w; simp [hpath.1 i w]
      rw [this]; exact memLp_const 0
    | succ k' =>
      exact sc7_memLp_of_sq_int ((hY i ⟨k', by omega⟩).1.sub hXm) (hY i ⟨k', by omega⟩).2
  have hgX_lp : ∀ i, MemLp (fun w => g i (X w)) 2 P := fun i =>
    sc7_memLp_of_lip_bound ((hgm i).comp hXm) hX_lp fun w => by
      calc ‖g i (X w)‖ = ‖g i a + (g i (X w) - g i a)‖ := by abel_nf
        _ ≤ ‖g i a‖ + ‖g i (X w) - g i a‖ := norm_add_le _ _
        _ ≤ ‖g i a‖ + β * ‖X w - a‖ := by linarith [hsm.2 i (X w) a]
  have hdg_lp : ∀ i (k : Fin K), MemLp (fun w => g i (Y i k.val w) - g i (X w)) 2 P := fun i k =>
    ((hYsub_lp i k.val k.isLt.le).norm.const_mul β).mono'
      (((hgm i).comp (hYsub_meas i k.val k.isLt.le)).sub ((hgm i).comp hXm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hsm.2 i (Y i k.val w) (X w))
  have hgY_lp : ∀ i (k : Fin K), MemLp (fun w => g i (Y i k.val w)) 2 P := fun i k =>
    ((hdg_lp i k).add (hgX_lp i)).ae_eq (Filter.Eventually.of_forall fun w => by
      change (g i (Y i k.val w) - g i (X w)) + g i (X w) = g i (Y i k.val w)
      abel)
  let ξ : Fin N → Fin K → Ω → E := fun i k w => U i (Y i k.val w) (z (i, k) w) - g i (Y i k.val w)
  have hU_lp : ∀ i (k : Fin K), MemLp (fun w => U i (Y i k.val w) (z (i, k) w)) 2 P := fun i k => by
    have heq : (fun w => U i (Y i k.val w) (z (i, k) w)) =
        fun w => -(l⁻¹) • ((Y i (k.val + 1) w - X w) - (Y i k.val w - X w)) := by
      ext w
      have hs := hpath.2 i k w; simp only [add_zero] at hs
      have hsub' : (Y i (k.val + 1) w - X w) - (Y i k.val w - X w) =
          -(l • U i (Y i k.val w) (z (i, k) w)) := by rw [hs]; abel
      rw [hsub', smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hlpos.ne', one_smul]
    rw [heq]
    exact ((hYsub_lp i (k.val + 1) (by omega)).sub (hYsub_lp i k.val k.isLt.le)).const_smul (-(l⁻¹))
  have hξ_lp : ∀ i (k : Fin K), MemLp (ξ i k) 2 P := fun i k => (hU_lp i k).sub (hgY_lp i k)
  have hξ_orth : ∀ i (k : Fin K)
      (aFn : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, k)) → T) → E),
      Measurable aFn → MemLp (fun w => aFn (X w, fun q => z q.1 w)) 2 P →
      (∫ w, ⟪aFn (X w, fun q => z q.1 w), ξ i k w⟫ ∂P) = 0 := by
    intro i k aFn haFn haLp
    obtain ⟨yFn, hyFnm, hyFn⟩ := sc7_Y_factor hUm hpath i k.val k.isLt.le (i, k) (fun r hr heq => by
      have hval : r.val = k.val := congrArg Fin.val (Prod.mk.inj heq).2; omega)
    have hWm : Measurable (fun w => (X w, fun q : ↥((univ : Finset (Fin N × Fin K)).erase (i, k)) => z q.1 w)) :=
      hXm.prodMk (measurable_pi_iff.mpr fun q => hzm q.1)
    have hInd := sc7_indepFun_erase_coord hXm hzm hXz hnoise.1 (i, k)
    have hmean : ∀ y, Integrable (fun w => U i y (z (i, k) w)) P ∧
        (∫ w, U i y (z (i, k) w) ∂P) = g i y := fun y =>
      ⟨(hnoise.2.2.2.2 i k y).2.2.1, (hnoise.2.2.2.2 i k y).2.2.2.1⟩
    have hint : Integrable (fun w =>
        ⟪aFn (X w, fun q => z q.1 w), U i (yFn (X w, fun q => z q.1 w)) (z (i, k) w) -
          g i (yFn (X w, fun q => z q.1 w))⟫) P := by
      have heq : (fun w => ⟪aFn (X w, fun q => z q.1 w),
          U i (yFn (X w, fun q => z q.1 w)) (z (i, k) w) - g i (yFn (X w, fun q => z q.1 w))⟫) =
          fun w => ⟪aFn (X w, fun q => z q.1 w), ξ i k w⟫ := by ext w; simp [ξ, hyFn w]
      rw [heq]; exact sc7_memLp_inner_int haLp (hξ_lp i k)
    simpa [ξ, hyFn] using sc7_indep_inner_zero hWm (hzm (i, k)) hInd haFn hyFnm (hUm i) (hgm i) hmean hint
  have hξ_var : ∀ i (k : Fin K), (∫ w, ‖ξ i k w‖ ^ 2 ∂P) ≤ σ ^ 2 := by
    intro i k
    obtain ⟨yFn, hyFnm, hyFn⟩ := sc7_Y_factor hUm hpath i k.val k.isLt.le (i, k) (fun r hr heq => by
      have hval : r.val = k.val := congrArg Fin.val (Prod.mk.inj heq).2; omega)
    have hWm : Measurable (fun w => (X w, fun q : ↥((univ : Finset (Fin N × Fin K)).erase (i, k)) => z q.1 w)) :=
      hXm.prodMk (measurable_pi_iff.mpr fun q => hzm q.1)
    have hInd := sc7_indepFun_erase_coord hXm hzm hXz hnoise.1 (i, k)
    have hint : Integrable (fun w => ‖U i (yFn (X w, fun q => z q.1 w)) (z (i, k) w) -
        g i (yFn (X w, fun q => z q.1 w))‖ ^ 2) P := by
      simpa [ξ, hyFn] using (hξ_lp i k).norm.integrable_sq
    simpa [ξ, hyFn] using sc7_indep_var_le hWm (hzm (i, k)) hInd hyFnm (hUm i) (hgm i)
      (fun y => (hnoise.2.2.2.2 i k y).2.2.2.2.2) hint
  let drift' : ℝ := scAvg (fun k : Fin K => scAvg (fun i => ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P))
  have hdrift_le : drift' ≤ drift := by
    have hper_i : ∀ i : Fin N,
        ∑ k : Fin K, (∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P) ≤
        ∑ k : Fin K, (∫ w, ‖Y i (k.val + 1) w - X w‖ ^ 2 ∂P) := fun i => by
      let q : ℕ → ℝ := fun n => ∫ w, ‖Y i n w - X w‖ ^ 2 ∂P
      have hq0 : q 0 = 0 := by simp [q, hpath.1 i]
      have hqK : 0 ≤ q K := integral_nonneg fun _ => sq_nonneg _
      change ∑ k : Fin K, q k.val ≤ ∑ k : Fin K, q (k.val + 1)
      rw [Fin.sum_univ_eq_sum_range q K, Fin.sum_univ_eq_sum_range (fun n => q (n + 1)) K]
      linarith [sum_range_succ q K, sum_range_succ' q K]
    dsimp [drift', drift]
    rw [← sc7_avg_sum_comm (fun i : Fin N => fun k : Fin K => ∫ w, ‖Y i k.val w - X w‖ ^ 2 ∂P),
        ← sc7_avg_sum_comm (fun i : Fin N => fun k : Fin K => ∫ w, ‖Y i (k.val + 1) w - X w‖ ^ 2 ∂P)]
    exact sc7_avg_mono fun i => smul_le_smul_of_nonneg_left (hper_i i) (inv_nonneg.mpr hKpos.le)
  have hdrift'_nn : 0 ≤ drift' := sc7_avg_nonneg fun _ => sc7_avg_nonneg fun _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hdrift_nn : 0 ≤ drift := le_trans hdrift'_nn hdrift_le
  have hcross_bound :
      -2 * t * ((K : ℝ) * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
          (∫ w, ⟪X w - a, U i (Y i k.val w) (z (i, k) w)⟫ ∂P) ≤
        -(μ * t / 2) * (∫ w, ‖X w - a‖ ^ 2 ∂P) -
          2 * t * ((∫ w, F (X w) ∂P) - F a) + 2 * β * t * drift' := by
    have hdropξ : ∀ i (k : Fin K),
        (∫ w, ⟪X w - a, U i (Y i k.val w) (z (i, k) w)⟫ ∂P) =
        (∫ w, ⟪X w - a, g i (Y i k.val w)⟫ ∂P) := fun i k => by
      have heq : (fun w => ⟪X w - a, U i (Y i k.val w) (z (i, k) w)⟫) =
          fun w => ⟪X w - a, g i (Y i k.val w)⟫ + ⟪X w - a, ξ i k w⟫ := by
        ext w; simp [ξ, inner_sub_right]
      rw [heq, integral_add (sc7_memLp_inner_int hX_lp (hgY_lp i k))
        (sc7_memLp_inner_int hX_lp (hξ_lp i k)),
        hξ_orth i k (fun u => u.1 - a) (measurable_fst.sub measurable_const) hX_lp, add_zero]
    have hpt : ∀ w, scAvg (fun k : Fin K => scAvg (fun i : Fin N =>
        ⟪g i (Y i k.val w), a - X w⟫)) ≤
        F a - F (X w) - μ / 4 * ‖X w - a‖ ^ 2 +
          β * scAvg (fun k : Fin K => scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2)) := fun w => by
      have hinner : ∀ k : Fin K, scAvg (fun i : Fin N => ⟪g i (Y i k.val w), a - X w⟫) ≤
          F a - F (X w) - μ / 4 * ‖X w - a‖ ^ 2 +
            β * scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2) := fun k => by
        calc scAvg (fun i : Fin N => ⟪g i (Y i k.val w), a - X w⟫)
            ≤ scAvg (fun i : Fin N => f i a - f i (X w) - μ / 4 * ‖X w - a‖ ^ 2 +
                β * ‖Y i k.val w - X w‖ ^ 2) :=
              sc7_avg_mono fun i => sc7_three_point hμ hμβ (hsm.1 i) (hsm.2 i) (hcv i)
                a (X w) (Y i k.val w)
          _ = F a - F (X w) - μ / 4 * ‖X w - a‖ ^ 2 +
                β * scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2) := by
              simp only [sc7_avg_add, sc7_avg_sub, sc7_avg_const hN, sc7_avg_mul_left, F]
      calc scAvg (fun k : Fin K => scAvg (fun i : Fin N => ⟪g i (Y i k.val w), a - X w⟫))
          ≤ scAvg (fun k : Fin K => F a - F (X w) - μ / 4 * ‖X w - a‖ ^ 2 +
              β * scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2)) := sc7_avg_mono hinner
        _ = F a - F (X w) - μ / 4 * ‖X w - a‖ ^ 2 +
              β * scAvg (fun k : Fin K => scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2)) := by
            simp only [sc7_avg_add, sc7_avg_const hK, sc7_avg_mul_left]
    have hi_term : ∀ i (k : Fin K), Integrable (fun w => ⟪g i (Y i k.val w), a - X w⟫) P :=
      fun i k => (sc7_memLp_inner_int (hgY_lp i k) hX_lp).neg.congr
        (Filter.Eventually.of_forall fun w => by
          change -⟪g i (Y i k.val w), X w - a⟫ = ⟪g i (Y i k.val w), a - X w⟫
          rw [show a - X w = -(X w - a) by abel, inner_neg_right])
    have hlhs_int : Integrable (fun w =>
        scAvg (fun k : Fin K => scAvg (fun i : Fin N => ⟪g i (Y i k.val w), a - X w⟫))) P := by
      simp only [scAvg, smul_eq_mul]
      exact (integrable_finsetSum univ fun k _ =>
        (integrable_finsetSum univ fun i _ => hi_term i k).const_mul _).const_mul _
    have hi_sq : ∀ i (k : Fin K), Integrable (fun w => ‖Y i k.val w - X w‖ ^ 2) P :=
      fun i k => (hYsub_lp i k.val k.isLt.le).norm.integrable_sq
    have hi_sq_i : ∀ k : Fin K, Integrable (fun w => ∑ i : Fin N, ‖Y i k.val w - X w‖ ^ 2) P :=
      fun k => integrable_finsetSum univ fun i _ => hi_sq i k
    have hi_sq_k : Integrable (fun w => ∑ k : Fin K, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Y i k.val w - X w‖ ^ 2) P :=
      integrable_finsetSum univ fun k _ => (hi_sq_i k).const_mul (N : ℝ)⁻¹
    have hdrift_int : Integrable (fun w =>
        scAvg (fun k : Fin K => scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2))) P :=
      hi_sq_k.const_mul (K : ℝ)⁻¹
    have hi_f1 : Integrable (fun w => F a - F (X w)) P := (integrable_const (F a)).sub hfX
    have hi_f2 : Integrable (fun w => μ / 4 * ‖X w - a‖ ^ 2) P := hXint.const_mul (μ / 4)
    have hi_f12 : Integrable (fun w => F a - F (X w) - μ / 4 * ‖X w - a‖ ^ 2) P := hi_f1.sub hi_f2
    have hi_f3 : Integrable (fun w =>
        β * scAvg (fun k : Fin K => scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2))) P :=
      hdrift_int.const_mul β
    have hrhs_int : Integrable (fun w => F a - F (X w) - μ / 4 * ‖X w - a‖ ^ 2 +
        β * scAvg (fun k : Fin K => scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2))) P :=
      hi_f12.add hi_f3
    have hint_ineq := integral_mono hlhs_int hrhs_int hpt
    have hlhs_eq : (∫ w, scAvg (fun k : Fin K => scAvg (fun i : Fin N =>
        ⟪g i (Y i k.val w), a - X w⟫)) ∂P) =
        -((K : ℝ) * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
          (∫ w, ⟪X w - a, g i (Y i k.val w)⟫ ∂P) := by
      simp only [scAvg, smul_eq_mul]
      rw [integral_const_mul, integral_finsetSum univ fun k _ =>
        (integrable_finsetSum univ fun i _ => hi_term i k).const_mul _]
      simp_rw [integral_const_mul, ← mul_sum]
      rw [show ∑ k : Fin K, (∫ w, ∑ i : Fin N, ⟪g i (Y i k.val w), a - X w⟫ ∂P) =
          ∑ k : Fin K, ∑ i : Fin N, ∫ w, ⟪g i (Y i k.val w), a - X w⟫ ∂P from
        sum_congr rfl fun k _ => integral_finsetSum univ fun i _ => hi_term i k, sum_comm]
      have hneg : ∀ i (k : Fin K), (∫ w, ⟪g i (Y i k.val w), a - X w⟫ ∂P) =
          -(∫ w, ⟪X w - a, g i (Y i k.val w)⟫ ∂P) := fun i k => by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        change ⟪g i (Y i k.val w), a - X w⟫ = -⟪X w - a, g i (Y i k.val w)⟫
        rw [real_inner_comm, show a - X w = -(X w - a) by abel, inner_neg_left]
      simp_rw [hneg, sum_neg_distrib]; field_simp [hKr, hNr]
    have hrhs_eq : (∫ w, (F a - F (X w) - μ / 4 * ‖X w - a‖ ^ 2 +
        β * scAvg (fun k : Fin K => scAvg (fun i : Fin N => ‖Y i k.val w - X w‖ ^ 2))) ∂P) =
        F a - (∫ w, F (X w) ∂P) - μ / 4 * (∫ w, ‖X w - a‖ ^ 2 ∂P) + β * drift' := by
      rw [integral_add hi_f12 hi_f3, integral_sub hi_f1 hi_f2,
          integral_sub (integrable_const (F a)) hfX,
          integral_const, integral_const_mul, integral_const_mul]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      have hdeq : (∫ w, scAvg (fun k : Fin K => scAvg (fun i : Fin N =>
          ‖Y i k.val w - X w‖ ^ 2)) ∂P) = drift' := by
        simp only [drift', scAvg, smul_eq_mul]
        rw [integral_const_mul, integral_finsetSum univ fun k _ => (hi_sq_i k).const_mul (N : ℝ)⁻¹]
        congr 1; refine sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_finsetSum univ fun i _ => hi_sq i k]
      rw [hdeq]
    rw [hlhs_eq, hrhs_eq] at hint_ineq
    simp_rw [hdropξ]
    linarith [mul_le_mul_of_nonneg_left hint_ineq (show 0 ≤ 2 * t by positivity)]
  let Ssets : Finset (Finset (Fin N)) := univ.powersetCard S
  have hWfull_m : Measurable (fun w => (X w, fun j => z j w)) :=
    hXm.prodMk (measurable_pi_iff.mpr hzm)
  choose Yfns hYfns_m hYfns_eq using fun i : Fin N => sc7_Y_full_factor hUm hpath i K le_rfl
  let Gsq : Finset (Fin N) → E × (Fin N × Fin K → T) → ℝ := fun J u =>
    ‖(u.1 - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Yfns i u - u.1)‖ ^ 2
  have hGsq_m : ∀ J, Measurable (Gsq J) := fun J =>
    ((measurable_fst.sub measurable_const).add
      ((Finset.measurable_sum J fun i _ => (hYfns_m i).sub measurable_fst).const_smul
        (p / (S : ℝ)))).norm.pow_const 2
  have hX'_J_lp : ∀ J : Finset (Fin N),
      MemLp (fun w => (X w - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)) 2 P := fun J =>
    hX_lp.add ((memLp_finsetSum J fun i _ => hYsub_lp i K le_rfl).const_smul (p / (S : ℝ)))
  have hGsq_int : ∀ J ∈ Ssets, Integrable (fun w => Gsq J (X w, fun j => z j w)) P := fun J _ => by
    have heq : (fun w => Gsq J (X w, fun j => z j w)) =
        fun w => ‖(X w - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)‖ ^ 2 := by
      ext w; simp [Gsq, ← hYfns_eq _ w]
    rw [heq]; exact (hX'_J_lp J).norm.integrable_sq
  have hX'_avg : (∫ w, ‖X' w - a‖ ^ 2 ∂P) =
      (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
        ∫ w, ‖(X w - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)‖ ^ 2 ∂P := by
    have h1 := sc7_subset_avg_integral hIm hWfull_m hIind hIcard hIunif hGsq_m hGsq_int
    have hlhs : (fun w => Gsq (I w) (X w, fun j => z j w)) = fun w => ‖X' w - a‖ ^ 2 := by
      ext w; simp only [Gsq, X', ← hYfns_eq _ w]; congr 2; abel
    have hrhs : ∀ J : Finset (Fin N), (fun w => Gsq J (X w, fun j => z j w)) =
        fun w => ‖(X w - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)‖ ^ 2 := fun J => by
      ext w; simp [Gsq, ← hYfns_eq _ w]
    rw [hlhs] at h1; simpa [hrhs, Ssets] using h1
  have hsum_cross_avg :
      (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
        (∫ w, 2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ ∂P) =
      -2 * t * ((K : ℝ) * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
        (∫ w, ⟪X w - a, U i (Y i k.val w) (z (i, k) w)⟫ ∂P) := by
    have hperJ : ∀ J : Finset (Fin N),
        (∫ w, 2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ ∂P) =
        -2 * p * l / (S : ℝ) * ∑ i ∈ J, ∑ k : Fin K,
          (∫ w, ⟪X w - a, U i (Y i k.val w) (z (i, k) w)⟫ ∂P) := fun J => by
      have heq : (fun w => 2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫) =
          fun w => (-2 * p * l / (S : ℝ)) * ∑ i ∈ J, ∑ k : Fin K,
            ⟪X w - a, U i (Y i k.val w) (z (i, k) w)⟫ := by
        ext w
        simp_rw [sc7_Y_tel hpath, sum_neg_distrib, inner_smul_right, inner_neg_right, inner_sum]
        rw [show ∑ i ∈ J, ⟪X w - a, l • ∑ k : Fin K, U i (Y i k.val w) (z (i, k) w)⟫ =
            l * ∑ i ∈ J, ∑ k : Fin K, ⟪X w - a, U i (Y i k.val w) (z (i, k) w)⟫ by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by rw [real_inner_smul_right, inner_sum]]
        ring
      rw [heq, integral_const_mul, integral_finsetSum J fun i _ =>
        integrable_finsetSum univ fun k _ => sc7_memLp_inner_int hX_lp (hU_lp i k)]
      congr 1
      exact sum_congr rfl fun i _ =>
        integral_finsetSum univ fun k _ => sc7_memLp_inner_int hX_lp (hU_lp i k)
    simp_rw [hperJ, ← mul_sum]
    rw [mul_left_comm (N.choose S : ℝ)⁻¹ (-2 * p * l / (S : ℝ)),
      sc7_sum_powersetCard_elem hN hS hSN]
    dsimp [t]; field_simp [hSr, hNr, hKr]
  have hconst_avg : (N.choose S : ℝ)⁻¹ * ∑ _J ∈ Ssets, (∫ w, ‖X w - a‖ ^ 2 ∂P) =
      ∫ w, ‖X w - a‖ ^ 2 ∂P := by
    have hch_ne : (N.choose S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hSN).ne'
    simp [Ssets, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, hch_ne]
  by_cases hbl : β * l ≤ 2
  · let Bf : Fin N → Ω → E := fun i w => -(l • ∑ k : Fin K, (g i (Y i k.val w) - g i (X w)))
    let Mf : Fin N → Ω → E := fun i w => -(l • ∑ k : Fin K, ξ i k w)
    have hBf_lp : ∀ i, MemLp (Bf i) 2 P := fun i =>
      ((memLp_finsetSum univ fun k _ => hdg_lp i k).const_smul l).neg
    have hMf_lp : ∀ i, MemLp (Mf i) 2 P := fun i =>
      ((memLp_finsetSum univ fun k _ => hξ_lp i k).const_smul l).neg
    have hnoise_avg := sc7_noise_avg_bound (p := p) hN hK hS hSN hβ hμ hlpos hbl hsm hcv hgm hzm hUm hXm
      hpath hYsub_meas hYsub_lp hgX_lp hdg_lp hξ_lp hξ_orth hξ_var
    have hA_avg :
        (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
          (∫ w, 2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 ∂P) ≤
        t * ((∫ w, F (X w) ∂P) - F a) +
          (1 - (S : ℝ) / (N : ℝ)) * (4 * t ^ 2 / (S : ℝ)) * G ^ 2 := by
      have hAi_int : ∀ J : Finset (Fin N),
          Integrable (fun w => ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2) P := fun J =>
        ((memLp_finsetSum J fun i _ => hgX_lp i).const_smul (S : ℝ)⁻¹).norm.integrable_sq
      have hpt_avg : ∀ w,
          (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets, ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 ≤
          (1 + 2 * B ^ 2) * (2 * β * (F (X w) - F a)) +
            2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) * G ^ 2 := fun w => by
        have h1 := sc7_subset_avg_norm_sq hN hS hSN (fun i => g i (X w))
        have h2 := hGavg_sq (X w)
        have h3 := hbgd_all (X w)
        have hSNnn : 0 ≤ 1 - (S : ℝ) / (N : ℝ) := by
          linarith [(div_le_one hNpos).mpr (show (S : ℝ) ≤ (N : ℝ) by exact_mod_cast hSN)]
        have hc1 : 2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) ≤ 2 := by
          have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
          have : 0 ≤ (S : ℝ) / (N : ℝ) := by positivity
          rw [div_le_iff₀ hSpos]; nlinarith
        have hFnn := hF_nn (X w)
        have hm1 := mul_le_mul_of_nonneg_left h3
          (show 0 ≤ 2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ 2 * β * B ^ 2 * (F (X w) - F a) by positivity)
        linarith
      have hswap : (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
          (∫ w, 2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 ∂P) =
          2 * t ^ 2 * ∫ w, ((N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
            ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2) ∂P := by
        simp_rw [integral_const_mul, ← mul_sum]
        rw [integral_finsetSum Ssets fun J _ => hAi_int J]
        ring
      rw [hswap]
      have hL_int : Integrable (fun w =>
          (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets, ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2) P :=
        (integrable_finsetSum Ssets fun J _ => hAi_int J).const_mul _
      have hi_Fsub : Integrable (fun w => F (X w) - F a) P := hfX.sub (integrable_const (F a))
      have hi_F1 : Integrable (fun w => (1 + 2 * B ^ 2) * (2 * β * (F (X w) - F a))) P :=
        (hi_Fsub.const_mul (2 * β)).const_mul (1 + 2 * B ^ 2)
      have hi_Fc : Integrable (fun _ : Ω => 2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) * G ^ 2) P :=
        integrable_const _
      have hR_int : Integrable (fun w => (1 + 2 * B ^ 2) * (2 * β * (F (X w) - F a)) +
          2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) * G ^ 2) P := hi_F1.add hi_Fc
      have hmono := integral_mono hL_int hR_int hpt_avg
      have hR_eq : (∫ w, ((1 + 2 * B ^ 2) * (2 * β * (F (X w) - F a)) +
          2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) * G ^ 2) ∂P) =
          (1 + 2 * B ^ 2) * (2 * β * ((∫ w, F (X w) ∂P) - F a)) +
            2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) * G ^ 2 := by
        rw [integral_add hi_F1 hi_Fc, integral_const_mul, integral_const_mul,
            integral_sub hfX (integrable_const (F a)), integral_const, integral_const]
        simp [probReal_univ, F]
      rw [hR_eq] at hmono
      have hcoef : 2 * t ^ 2 * ((1 + 2 * B ^ 2) * (2 * β)) ≤ t := by
        have h48 : 4 * (1 + 2 * B ^ 2) * β * t ≤ 8 * (1 + B ^ 2) * β * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hβ.le) htpos.le
        calc 2 * t ^ 2 * ((1 + 2 * B ^ 2) * (2 * β))
            = (4 * (1 + 2 * B ^ 2) * β * t) * t := by ring
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right (h48.trans hBfact) htpos.le
          _ = t := one_mul t
      have h1 := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * t ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_right hcoef hFint_nn
      linarith [show 2 * t ^ 2 * (2 * (1 - (S : ℝ) / (N : ℝ)) / (S : ℝ) * G ^ 2) =
        (1 - (S : ℝ) / (N : ℝ)) * (4 * t ^ 2 / (S : ℝ)) * G ^ 2 by ring]
    have hB_avg := sc7_B_avg_bound hN hK hS hSN hβ hlpos hp hβt_le hsm.2 hYsub_lp hdg_lp
    have hperJ_bound : ∀ J ∈ Ssets,
        (∫ w, ‖(X w - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)‖ ^ 2 ∂P) ≤
        (∫ w, ‖X w - a‖ ^ 2 ∂P) +
          (∫ w, 2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ ∂P) +
          (∫ w, 2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 ∂P) +
          (∫ w, 3 * ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 ∂P) +
          (∫ w, (‖(p / (S : ℝ)) • ∑ i ∈ J, (Bf i w + Mf i w)‖ ^ 2 -
            ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2) ∂P) := fun J _ => by
      let AJ : Ω → E := fun w => -(t • ((S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)))
      let BJ : Ω → E := fun w => (p / (S : ℝ)) • ∑ i ∈ J, Bf i w
      let MJ : Ω → E := fun w => (p / (S : ℝ)) • ∑ i ∈ J, Mf i w
      have hAJ_lp : MemLp AJ 2 P :=
        (((memLp_finsetSum J fun i _ => hgX_lp i).const_smul (S : ℝ)⁻¹).const_smul t).neg
      have hBJ_lp : MemLp BJ 2 P := (memLp_finsetSum J fun i _ => hBf_lp i).const_smul (p / (S : ℝ))
      have hMJ_lp : MemLp MJ 2 P := (memLp_finsetSum J fun i _ => hMf_lp i).const_smul (p / (S : ℝ))
      have hstep_eq : ∀ w, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w) = AJ w + BJ w + MJ w := fun w => by
        have h1 : ∀ i, Y i K w - X w = -((K : ℝ) * l) • g i (X w) + Bf i w + Mf i w := fun i => by
          rw [sc7_Y_tel hpath i w]; simp only [Bf, Mf, ξ]
          have hs : ∑ k : Fin K, U i (Y i k.val w) (z (i, k) w) =
              (∑ _k : Fin K, g i (X w)) +
              (∑ k : Fin K, (g i (Y i k.val w) - g i (X w))) +
              (∑ k : Fin K, (U i (Y i k.val w) (z (i, k) w) - g i (Y i k.val w))) := by
            rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by abel
          rw [hs, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_add, smul_add, smul_smul, neg_add, neg_add]
          rw [show -((l * (K : ℝ)) • g i (X w)) = -((K : ℝ) * l) • g i (X w) by
            rw [mul_comm, neg_smul]]
        simp_rw [h1, sum_add_distrib, smul_add]
        simp only [AJ, BJ, MJ, ← smul_sum, smul_smul]
        congr 2
        have hceq : p / (S : ℝ) * ((K : ℝ) * l) = t * (S : ℝ)⁻¹ := by dsimp [t]; ring
        rw [mul_neg, hceq, neg_smul]
      have hAM0 : (∫ w, 2 * ⟪AJ w, MJ w⟫ ∂P) = 0 := by
        have heq : (fun w => 2 * ⟪AJ w, MJ w⟫) =
            fun w => (-2 * p * l / (S : ℝ)) * ∑ i ∈ J, ∑ k : Fin K, ⟪AJ w, ξ i k w⟫ := by
          ext w
          simp only [MJ, Mf, inner_smul_right, inner_sum, inner_neg_right, sum_neg_distrib,
            ← mul_sum]
          ring
        rw [heq, integral_const_mul, integral_finsetSum J fun i _ =>
          integrable_finsetSum univ fun k _ => sc7_memLp_inner_int hAJ_lp (hξ_lp i k)]
        refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => ?_)
        rw [integral_finsetSum univ fun k _ => sc7_memLp_inner_int hAJ_lp (hξ_lp i k)]
        refine sum_eq_zero fun k _ => ?_
        have hAJ_fn : Measurable (fun u : E × (↥((univ : Finset (Fin N × Fin K)).erase (i, k)) → T) =>
            -(t • ((S : ℝ)⁻¹ • ∑ j ∈ J, g j u.1))) :=
          (((Finset.measurable_sum J fun j _ => (hgm j).comp measurable_fst).const_smul
            (S : ℝ)⁻¹).const_smul t).neg
        simpa [AJ] using hξ_orth i k _ hAJ_fn hAJ_lp
      have hpt : ∀ w,
          ‖(X w - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)‖ ^ 2 ≤
          ‖X w - a‖ ^ 2 +
            2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ +
            2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 +
            3 * ‖BJ w‖ ^ 2 + (‖BJ w + MJ w‖ ^ 2 - ‖BJ w‖ ^ 2) + 2 * ⟪AJ w, MJ w⟫ := fun w => by
        have hAB : ‖AJ w + BJ w‖ ^ 2 ≤ 2 * ‖AJ w‖ ^ 2 + 2 * ‖BJ w‖ ^ 2 := by
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (AJ w) (BJ w)) 2,
            sq_nonneg (‖AJ w‖ - ‖BJ w‖)]
        have hAn : ‖AJ w‖ ^ 2 = t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 := by
          simp [AJ, norm_smul, Real.norm_of_nonneg htpos.le, mul_pow]
        have h1 : ‖(X w - a) + (AJ w + BJ w + MJ w)‖ ^ 2 =
            ‖X w - a‖ ^ 2 + 2 * ⟪X w - a, AJ w + BJ w + MJ w⟫ +
              ‖AJ w + BJ w‖ ^ 2 + 2 * ⟪AJ w, MJ w⟫ + (‖BJ w + MJ w‖ ^ 2 - ‖BJ w‖ ^ 2) := by
          rw [norm_add_sq_real, norm_add_sq_real (AJ w + BJ w) (MJ w),
            norm_add_sq_real (BJ w) (MJ w), inner_add_left (AJ w) (BJ w) (MJ w)]; ring
        rw [hstep_eq w, h1]
        have h2AB : ‖AJ w + BJ w‖ ^ 2 ≤
            2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 + 2 * ‖BJ w‖ ^ 2 := by
          calc ‖AJ w + BJ w‖ ^ 2 ≤ 2 * ‖AJ w‖ ^ 2 + 2 * ‖BJ w‖ ^ 2 := hAB
            _ = 2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 + 2 * ‖BJ w‖ ^ 2 := by
              rw [hAn]; ring
        linarith only [h2AB, sq_nonneg ‖BJ w‖]
      have hBM_eq : ∀ w, BJ w + MJ w = (p / (S : ℝ)) • ∑ i ∈ J, (Bf i w + Mf i w) := fun w => by
        simp [BJ, MJ, sum_add_distrib, smul_add]
      have hi_c : Integrable (fun w => 2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫) P :=
        (sc7_memLp_inner_int hX_lp
          ((memLp_finsetSum J fun i _ => hYsub_lp i K le_rfl).const_smul (p / (S : ℝ)))).const_mul 2
      have hi_A : Integrable (fun w => 2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2) P :=
        (((memLp_finsetSum J fun i _ => hgX_lp i).const_smul (S : ℝ)⁻¹).norm.integrable_sq).const_mul (2 * t ^ 2)
      have hi_B : Integrable (fun w => 3 * ‖BJ w‖ ^ 2) P := hBJ_lp.norm.integrable_sq.const_mul 3
      have hi_N : Integrable (fun w => ‖BJ w + MJ w‖ ^ 2 - ‖BJ w‖ ^ 2) P :=
        (hBJ_lp.add hMJ_lp).norm.integrable_sq.sub hBJ_lp.norm.integrable_sq
      have hi_AM : Integrable (fun w => 2 * ⟪AJ w, MJ w⟫) P := (sc7_memLp_inner_int hAJ_lp hMJ_lp).const_mul 2
      have hi1 : Integrable (fun w => ‖X w - a‖ ^ 2 +
          2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫) P := hXint.add hi_c
      have hi2 : Integrable (fun w => ‖X w - a‖ ^ 2 +
          2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ +
          2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2) P := hi1.add hi_A
      have hi3 : Integrable (fun w => ‖X w - a‖ ^ 2 +
          2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ +
          2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 + 3 * ‖BJ w‖ ^ 2) P := hi2.add hi_B
      have hi4 : Integrable (fun w => ‖X w - a‖ ^ 2 +
          2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ +
          2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 + 3 * ‖BJ w‖ ^ 2 +
          (‖BJ w + MJ w‖ ^ 2 - ‖BJ w‖ ^ 2)) P := hi3.add hi_N
      have hi5 : Integrable (fun w => ‖X w - a‖ ^ 2 +
          2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ +
          2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 + 3 * ‖BJ w‖ ^ 2 +
          (‖BJ w + MJ w‖ ^ 2 - ‖BJ w‖ ^ 2) + 2 * ⟪AJ w, MJ w⟫) P := hi4.add hi_AM
      have hmono := integral_mono (hX'_J_lp J).norm.integrable_sq hi5 hpt
      rw [integral_add hi4 hi_AM, integral_add hi3 hi_N, integral_add hi2 hi_B,
          integral_add hi1 hi_A, integral_add hXint hi_c, hAM0, add_zero] at hmono
      simpa only [BJ, MJ, hBM_eq] using hmono
    rw [hX'_avg]
    have hsum_le := mul_le_mul_of_nonneg_left (sum_le_sum hperJ_bound)
      (inv_nonneg.mpr (Nat.cast_nonneg (N.choose S)))
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
        mul_add, mul_add, mul_add, mul_add, hconst_avg, hsum_cross_avg] at hsum_le
    have hnoise_avg' :
        (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
          ∫ w, ‖(p / (S : ℝ)) • ∑ i ∈ J, (Bf i w + Mf i w)‖ ^ 2 -
            ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 ∂P ≤
        t ^ 2 * σ ^ 2 / ((K : ℝ) * (S : ℝ)) := hnoise_avg
    have hB_avg' :
        (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
          ∫ w, 3 * ‖(p / (S : ℝ)) • ∑ i ∈ J, Bf i w‖ ^ 2 ∂P ≤
        β * t * drift' := hB_avg
    have hcross' :
        -2 * t * ((K : ℝ) * (N : ℝ))⁻¹ * ∑ i, ∑ k, ∫ w, ⟪X w - a, U i (Y i k.val w) (z (i, k) w)⟫ ∂P ≤
        -(μ * t / 2) * (∫ w, ‖X w - a‖ ^ 2 ∂P) -
          2 * t * ((∫ w, scAvg (fun i => f i (X w)) ∂P) - scAvg (fun i => f i a)) +
          2 * β * t * drift' := hcross_bound
    have hA_avg' :
        (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
          ∫ w, 2 * t ^ 2 * ‖(S : ℝ)⁻¹ • ∑ i ∈ J, g i (X w)‖ ^ 2 ∂P ≤
        t * ((∫ w, scAvg (fun i => f i (X w)) ∂P) - scAvg (fun i => f i a)) +
          (1 - (S : ℝ) / (N : ℝ)) * (4 * t ^ 2 / (S : ℝ)) * G ^ 2 := hA_avg
    linarith only [hsum_le, hcross', hA_avg', hB_avg', hnoise_avg',
      mul_le_mul_of_nonneg_left hdrift_le (show 0 ≤ 3 * β * t by positivity)]
  · push Not at hbl
    have hpK_lt : p * (K : ℝ) < 1 / 32 := by
      have h1B : (2 : ℝ) ≤ 1 + B ^ 2 := by nlinarith only [hB]
      have h1 : 16 * (β * l) * (p * (K : ℝ)) ≤ 1 := by
        dsimp [t] at hBfact
        calc 16 * (β * l) * (p * (K : ℝ))
            = 8 * 2 * β * ((K : ℝ) * p * l) := by ring
          _ ≤ 8 * (1 + B ^ 2) * β * ((K : ℝ) * p * l) := by
              have : 0 ≤ 8 * β * ((K : ℝ) * p * l) := by positivity
              nlinarith only [h1B, this]
          _ ≤ 1 := hBfact
      have h2 : 32 * (p * (K : ℝ)) < 16 * (β * l) * (p * (K : ℝ)) := by
        have hpk : 0 < p * (K : ℝ) := mul_pos hp hKpos
        nlinarith only [hbl, hpk]
      linarith only [h1, h2]
    have hp_lt : p < 1 / 32 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith only [hpK_lt, hK1, hp]
    have hp2K_le : p ^ 2 * (K : ℝ) ≤ β * t := by
      dsimp [t]
      calc p ^ 2 * (K : ℝ) = p * ((K : ℝ) * p) := by ring
        _ ≤ 2 * ((K : ℝ) * p) := mul_le_mul_of_nonneg_right (by linarith only [hp_lt]) (by positivity)
        _ ≤ (β * l) * ((K : ℝ) * p) := mul_le_mul_of_nonneg_right hbl.le (by positivity)
        _ = β * ((K : ℝ) * p * l) := by ring
    have hperJ_bound : ∀ J ∈ Ssets,
        (∫ w, ‖(X w - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)‖ ^ 2 ∂P) ≤
        (∫ w, ‖X w - a‖ ^ 2 ∂P) +
          (∫ w, 2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ ∂P) +
          p ^ 2 / (S : ℝ) * ∑ i ∈ J, (∫ w, ‖Y i K w - X w‖ ^ 2 ∂P) := fun J hJ => by
      have hJcard : J.card = S := (mem_powersetCard.mp hJ).2
      have hpt : ∀ w,
          ‖(X w - a) + (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)‖ ^ 2 ≤
          ‖X w - a‖ ^ 2 +
            2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫ +
            p ^ 2 / (S : ℝ) * ∑ i ∈ J, ‖Y i K w - X w‖ ^ 2 := fun w => by
        rw [norm_add_sq_real]
        have hq : ‖(p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)‖ ^ 2 ≤
            p ^ 2 / (S : ℝ) * ∑ i ∈ J, ‖Y i K w - X w‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ p / (S : ℝ) by positivity), mul_pow]
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J (fun i => Y i K w - X w)) 2
          have h2 := sq_sum_le_card_mul_sum_sq (s := J) (f := fun i => ‖Y i K w - X w‖)
          rw [hJcard] at h2
          have hceq : (p / (S : ℝ)) ^ 2 * (S : ℝ) = p ^ 2 / (S : ℝ) := by field_simp [hSr]
          calc (p / (S : ℝ)) ^ 2 * ‖∑ i ∈ J, (Y i K w - X w)‖ ^ 2
              ≤ (p / (S : ℝ)) ^ 2 * ((S : ℝ) * ∑ i ∈ J, ‖Y i K w - X w‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
            _ = ((p / (S : ℝ)) ^ 2 * (S : ℝ)) * ∑ i ∈ J, ‖Y i K w - X w‖ ^ 2 := by ring
            _ = p ^ 2 / (S : ℝ) * ∑ i ∈ J, ‖Y i K w - X w‖ ^ 2 := by rw [hceq]
        linarith only [hq]
      have hi_c : Integrable (fun w => 2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫) P :=
        (sc7_memLp_inner_int hX_lp
          ((memLp_finsetSum J fun i _ => hYsub_lp i K le_rfl).const_smul (p / (S : ℝ)))).const_mul 2
      have hi_hc : Integrable (fun w => ‖X w - a‖ ^ 2 +
          2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫) P := hXint.add hi_c
      have hi_q : Integrable (fun w => p ^ 2 / (S : ℝ) * ∑ i ∈ J, ‖Y i K w - X w‖ ^ 2) P :=
        (integrable_finsetSum J fun i _ =>
          (hYsub_lp i K le_rfl).norm.integrable_sq).const_mul (p ^ 2 / (S : ℝ))
      have hi_hcq : Integrable (fun w =>
          (‖X w - a‖ ^ 2 + 2 * ⟪X w - a, (p / (S : ℝ)) • ∑ i ∈ J, (Y i K w - X w)⟫) +
          p ^ 2 / (S : ℝ) * ∑ i ∈ J, ‖Y i K w - X w‖ ^ 2) P := hi_hc.add hi_q
      have hmono := integral_mono (hX'_J_lp J).norm.integrable_sq hi_hcq hpt
      rw [integral_add hi_hc hi_q, integral_add hXint hi_c,
        integral_const_mul (p ^ 2 / (S : ℝ)),
        integral_finsetSum J fun i _ => (hYsub_lp i K le_rfl).norm.integrable_sq] at hmono
      exact hmono
    rw [hX'_avg]
    have hsum_le := mul_le_mul_of_nonneg_left (sum_le_sum hperJ_bound)
      (inv_nonneg.mpr (Nat.cast_nonneg (N.choose S)))
    simp only [sum_add_distrib, mul_add] at hsum_le
    have hlast : (N.choose S : ℝ)⁻¹ * ∑ J ∈ Ssets,
        (p ^ 2 / (S : ℝ) * ∑ i ∈ J, (∫ w, ‖Y i K w - X w‖ ^ 2 ∂P)) ≤ β * t * drift := by
      rw [← mul_sum, mul_left_comm (N.choose S : ℝ)⁻¹ (p ^ 2 / (S : ℝ)),
        sc7_sum_powersetCard_elem hN hS hSN]
      have hYK_le : (N : ℝ)⁻¹ * ∑ i : Fin N, (∫ w, ‖Y i K w - X w‖ ^ 2 ∂P) ≤ (K : ℝ) * drift := by
        let klast : Fin K := ⟨K - 1, by omega⟩
        have hklast : klast.val + 1 = K := by dsimp [klast]; omega
        let fk : Fin K → ℝ := fun k => scAvg (fun i : Fin N => ∫ w, ‖Y i (k.val + 1) w - X w‖ ^ 2 ∂P)
        have hfk_nn : ∀ k ∈ (univ : Finset (Fin K)), 0 ≤ fk k :=
          fun k _ => sc7_avg_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
        have hterm : fk klast ≤ ∑ k : Fin K, fk k := single_le_sum hfk_nn (mem_univ klast)
        have hKdrift : (K : ℝ) * drift = ∑ k : Fin K, fk k := by
          simp [drift, fk, scAvg, hKr]
        rw [hKdrift]; simpa [fk, scAvg, hklast] using hterm
      calc p ^ 2 / (S : ℝ) * ((S : ℝ) / (N : ℝ) * ∑ i : Fin N, (∫ w, ‖Y i K w - X w‖ ^ 2 ∂P))
          = p ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, (∫ w, ‖Y i K w - X w‖ ^ 2 ∂P)) := by
            field_simp [hSr, hNr]
        _ ≤ p ^ 2 * ((K : ℝ) * drift) := mul_le_mul_of_nonneg_left hYK_le (sq_nonneg p)
        _ = p ^ 2 * (K : ℝ) * drift := by ring
        _ ≤ β * t * drift := mul_le_mul_of_nonneg_right hp2K_le hdrift_nn
    rw [hconst_avg, hsum_cross_avg] at hsum_le
    have ht1_nn : 0 ≤ t ^ 2 * σ ^ 2 / ((K : ℝ) * (S : ℝ)) := by positivity
    have ht2_nn : 0 ≤ (1 - (S : ℝ) / (N : ℝ)) * (4 * t ^ 2 / (S : ℝ)) * G ^ 2 := by
      have : (S : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hSN)
      have : 0 ≤ 1 - (S : ℝ) / (N : ℝ) := by linarith
      positivity
    linarith only [hsum_le, hcross_bound, hlast, hFint_nn, htpos, ht1_nn, ht2_nn,
      mul_le_mul_of_nonneg_left hdrift_le (show 0 ≤ 2 * β * t by positivity),
      mul_nonneg htpos.le hFint_nn]

end Sub.S8862
