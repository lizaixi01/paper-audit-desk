import Mathlib
import Audit.A8731

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11054

open Audit.A8731 Finset Filter Topology
open scoped Classical

theorem kaTDot {d : ℕ} {F : (Fin d → ℝ) → ℝ} (x v : Fin d → ℝ) :
    dot v (grad F x) = fderiv ℝ F x v := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : Fin d → ℝ) := by
    ext j
    simp [Pi.single_apply, mul_ite]
  conv_rhs => rw [hv, map_sum]
  simp only [dot, grad, map_smul, smul_eq_mul]

theorem kaTInside {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x y : Fin d → ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dot (y-x) (grad F x) ≤ F y - F x := by
  let L : ℝ →ᵃ[ℝ] (Fin d → ℝ) := AffineMap.lineMap x y
  have h0 : L 0 = x := AffineMap.lineMap_apply_zero _ _
  have h1 : L 1 = y := AffineMap.lineMap_apply_one _ _
  have hcv := h.2.2.2.2.1.convexOn.comp_affineMap L
  have hd := (h.2.2.2.2.2.1.differentiableOn (by simp)).differentiableAt (h.1.mem_nhds hx)
  have hl : HasDerivAt L (y-x) 0 := AffineMap.hasDerivAt_lineMap
  have hf : HasFDerivAt F (fderiv ℝ F x) (L 0) := by rw [h0]; exact hd.hasFDerivAt
  have hs := hcv.le_slope_of_hasDerivAt
    (show (0:ℝ) ∈ L ⁻¹' D by simpa only [Set.mem_preimage, h0] using hx)
    (show (1:ℝ) ∈ L ⁻¹' D by simpa only [Set.mem_preimage, h1] using hy)
    zero_lt_one (hf.comp_hasDerivAt 0 hl)
  rw [kaTDot]
  simpa [slope_def_field, h0, h1] using hs

theorem kaTangent {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x y : Fin d → ℝ} (hx : x ∈ D) (hy : y ∈ closure D) :
    dot (y-x) (grad F x) ≤ F y - F x := by
  have : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
  have hf : Tendsto F (𝓝[D] y) (𝓝 (F y)) :=
    (h.2.2.2.1 y hy).mono_left (nhdsWithin_mono _ subset_closure)
  have hd : Continuous (fun z => dot (z-x) (grad F x)) := by
    unfold dot
    fun_prop
  refine le_of_tendsto_of_tendsto (hd.continuousWithinAt (x := y) (s := D))
    (hf.sub tendsto_const_nhds) ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  exact kaTInside h hx hz

theorem kaStrict {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x y : Fin d → ℝ} (hx : x ∈ D) (hy : y ∈ D) (hne : y ≠ x) :
    dot (y-x) (grad F x) < F y - F x := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hs : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have hm := h.2.1 hy hx hp.le hp.le hs
  have hcv := h.2.2.2.2.1.2 hy hx hne hp hp hs
  have ht := kaTInside h hx hm
  rw [show ((1:ℝ)/2) • y + ((1:ℝ)/2) • x - x = ((1:ℝ)/2) • (y-x) by module,
    kaTDot, map_smul, smul_eq_mul] at ht
  rw [kaTDot]
  simp only [smul_eq_mul] at hcv
  linarith only [ht, hcv]

theorem kaTAt {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) (x : Fin d → ℝ) {y : Fin d → ℝ} (hy : y ∈ D) :
    ((F y + dot (x-y) (grad F y) : ℝ) : EReal) ≤ fenchelBidualEReal D F x := by
  have hdual : fenchelDualEReal D F (grad F y) ≤ ((dot y (grad F y) - F y : ℝ) : EReal) := by
    refine iSup_le fun z => iSup_le fun hz => EReal.coe_le_coe_iff.mpr ?_
    have ht := kaTangent h hy hz
    rw [kaTDot, map_sub] at ht
    rw [kaTDot, kaTDot]
    linarith only [ht]
  unfold fenchelBidualEReal
  refine le_iSup_of_le (grad F y) ?_
  refine le_trans ?_ (EReal.sub_le_sub (le_refl _) hdual)
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff, kaTDot, kaTDot, kaTDot, map_sub]
  exact le_of_eq (by ring)

theorem kaTPath {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) (x : Fin d → ℝ) {z : Fin d → ℝ} (hz : z ∈ D)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (hy : t • z + (1-t) • x ∈ D) :
    (((F (t • z + (1-t) • x) - t * F z) / (1-t) : ℝ) : EReal) ≤
      fenchelBidualEReal D F x := by
  let y := t • z + (1-t) • x
  have he : t • (z-y) + (1-t) • (x-y) = 0 := by unfold y; module
  have hd := congrArg (fderiv ℝ F y) he
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at hd
  have htan := kaTInside h (y := z) (x := y) hy hz
  rw [kaTDot] at htan
  refine le_trans ?_ (kaTAt h x (y := y) hy)
  rw [EReal.coe_le_coe_iff, div_le_iff₀ (sub_pos.mpr ht'), kaTDot]
  change F y - t * F z ≤ (F y + fderiv ℝ F y (x-y)) * (1-t)
  linarith only [hd, mul_le_mul_of_nonneg_left htan ht.le]

theorem kaBi {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x : Fin d → ℝ} (hx : x ∈ closure D) :
    fenchelBidualEReal D F x = (F x : EReal) := by
  apply le_antisymm
  · refine iSup_le fun u => ?_
    have hd : ((dot x u - F x : ℝ) : EReal) ≤ fenchelDualEReal D F u :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    refine (EReal.sub_le_sub (le_refl _) hd).trans ?_
    rw [← EReal.coe_sub, sub_sub_cancel]
  · obtain ⟨z, hz⟩ := h.2.2.1
    let Y := fun t : ℝ => t • z + (1-t) • x
    have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ Y t ∈ D := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht ht'
      have hz' : z ∈ interior D := by rw [h.1.interior_eq]; exact hz
      exact ⟨ht, ht', interior_subset (h.2.1.combo_interior_closure_mem_interior hz' hx
        ht (sub_nonneg.mpr (le_of_lt ht')) (by ring))⟩
    have hy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have hc : Continuous Y := by unfold Y; fun_prop
      simpa [Y] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    have hy' : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝[closure D] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy, hev.mono fun _ ht => subset_closure ht.2.2⟩
    have hf : Tendsto (fun t => F (Y t)) (𝓝[>] (0:ℝ)) (𝓝 (F x)) :=
      (h.2.2.2.1 x hx).tendsto.comp hy'
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hl : Tendsto (fun t : ℝ => (F (Y t) - t * F z) / (1-t))
        (𝓝[>] (0:ℝ)) (𝓝 (F x)) := by
      simpa [Pi.div_def] using (hf.sub (hi.mul_const (F z))).div
        ((tendsto_const_nhds (x := (1:ℝ))).sub hi) (by norm_num)
    refine le_of_tendsto (EReal.tendsto_coe.mpr hl) ?_
    exact hev.mono fun t ht => kaTPath h x hz ht.1 ht.2.1 ht.2.2

noncomputable def kaL {d : ℕ} (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight (x i)

theorem kaLVal {d : ℕ} (u v : Fin d → ℝ) : kaL u v = dot v u := by
  simp [kaL, dot]

theorem kaLComm {d : ℕ} (u v : Fin d → ℝ) : kaL u v = kaL v u := by
  simp only [kaLVal, dot, mul_comm]

theorem kaLPlus {d : ℕ} (u v x : Fin d → ℝ) :
    kaL (u+v) x = kaL u x + kaL v x := by
  rw [kaLComm, map_add, kaLComm x u, kaLComm x v]

theorem kaLEst {d : ℕ} (x v : Fin d → ℝ) : kaL v x ≤ (d:ℝ)*‖x‖*‖v‖ := by
  rw [kaLVal, dot, mul_assoc]
  apply le_trans (b := ∑ _i : Fin d, ‖x‖ * ‖v‖)
  · refine sum_le_sum fun i _ => ?_
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, norm_mul]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
  · simp

theorem kaLGrad {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    kaL x (Pi.single i 1) = x i := by
  simp [kaLVal, dot, Pi.single_apply]

theorem kaExact {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x : Fin d → ℝ} (hx : x ∈ D) :
    fenchelDual D F (grad F x) = kaL (grad F x) x - F x := by
  have hh : fenchelDualEReal D F (grad F x) = ((kaL (grad F x) x - F x : ℝ) : EReal) := by
    unfold fenchelDualEReal
    apply le_antisymm
    · refine iSup_le fun y => iSup_le fun hy => EReal.coe_le_coe ?_
      have ht := kaTangent h hx hy
      rw [← kaLVal, map_sub] at ht
      rw [← kaLVal]
      linarith
    · rw [kaLVal]
      exact le_iSup₂ (f := fun y (_ : y ∈ closure D) => ((dot y (grad F x) - F y : ℝ) : EReal))
        x (subset_closure hx)
  rw [fenchelDual, hh, EReal.toReal_coe]

theorem kaSphere {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x : Fin d → ℝ} (hx : x ∈ D) {r : ℝ} (hr : 0 < r)
    (hb : Metric.closedBall x r ⊆ D) :
    ∃ m : ℝ, 0 < m ∧ ∀ y ∈ Metric.sphere x r,
      m ≤ F y - F x - kaL (grad F x) (y-x) := by
  let g := fun y => F y - F x - kaL (grad F x) (y-x)
  have hs : Metric.sphere x r ⊆ D := Metric.sphere_subset_closedBall.trans hb
  by_cases hn : (Metric.sphere x r).Nonempty
  · have hc : ContinuousOn g (Metric.sphere x r) :=
      ((h.2.2.2.1.mono (hs.trans subset_closure)).sub continuousOn_const).sub
        ((kaL (grad F x)).continuous.comp (continuous_id.sub continuous_const)).continuousOn
    obtain ⟨z,hz,hmin⟩ := (isCompact_sphere x r).exists_isMinOn hn hc
    refine ⟨g z, ?_, fun y hy => hmin hy⟩
    unfold g
    rw [kaLVal, sub_pos]
    apply kaStrict h hx (hs hz)
    intro he
    rw [Metric.mem_sphere, he, dist_self] at hz
    exact hr.ne hz
  · exact ⟨1, one_pos, fun y hy => (hn ⟨y,hy⟩).elim⟩

theorem kaOutside {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x : Fin d → ℝ} (hx : x ∈ D) {r : ℝ} (hr : 0 < r)
    (hb : Metric.closedBall x r ⊆ D) (u : Fin d → ℝ)
    (hs : ∀ z ∈ Metric.sphere x r, kaL u (z-x) ≤ F z - F x)
    {y : Fin d → ℝ} (hy : y ∈ closure D) (hd : r ≤ ‖y-x‖) :
    kaL u (y-x) ≤ F y - F x := by
  let t := r / ‖y-x‖
  have ht : 0 < t := div_pos hr (hr.trans_le hd)
  have ht' : t ≤ 1 := (div_le_one (hr.trans_le hd)).mpr hd
  let z := x + t • (y-x)
  have hz : z ∈ Metric.sphere x r := by
    rw [Metric.mem_sphere, dist_eq_norm, show z-x = t • (y-x) by unfold z; abel,
      norm_smul, Real.norm_of_nonneg ht.le]
    exact div_mul_cancel₀ _ (hr.trans_le hd).ne'
  have hzd := hb (Metric.sphere_subset_closedBall hz)
  have ha := kaTangent h hzd (subset_closure hx)
  have hc := kaTangent h hzd hy
  have hu := hs z hz
  rw [← kaLVal, show x-z = -(t • (y-x)) by unfold z; abel, map_neg, map_smul, smul_eq_mul] at ha
  rw [← kaLVal, show y-z = y-x-t • (y-x) by unfold z; abel, map_sub, map_smul, smul_eq_mul] at hc
  rw [show z-x = t • (y-x) by unfold z; abel, map_smul, smul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ ht
  linarith only [hu, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hc ht.le]

theorem kaClose {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x : Fin d → ℝ} (hx : x ∈ D)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : Fin d → ℝ), ∀ y ∈ closure D,
      kaL (grad F x + v) (y-x) ≤ F y - F x + ε * ‖v‖ := by
  obtain ⟨a,ha,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.1.mem_nhds hx)
  let r := min a (ε / ((d:ℝ) + 1))
  have hr : 0 < r := lt_min ha (by positivity)
  have hb' : Metric.closedBall x r ⊆ D := (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hb
  have he' : d*r ≤ ε := by
    have hp := (le_div_iff₀ (by positivity : 0 < (d:ℝ) + 1)).mp
      (show r ≤ ε / ((d:ℝ)+1) from min_le_right _ _)
    linarith
  obtain ⟨m,hm,hgap⟩ := kaSphere h hx hr hb'
  have hn : ∀ᶠ v in 𝓝 (0 : Fin d → ℝ), ε * ‖v‖ < m :=
    (continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds (by simpa using hm))
  filter_upwards [hn] with v hv
  have hlocal (y : Fin d → ℝ) (hy : ‖y-x‖ ≤ r) : kaL v (y-x) ≤ ε * ‖v‖ :=
    (kaLEst _ _).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg d)).trans he') (norm_nonneg _))
  intro y hy
  rcases le_total ‖y-x‖ r with hd|hd
  · rw [kaLPlus]
    exact add_le_add (by rw [kaLVal]; exact kaTangent h hx hy) (hlocal y hd)
  · refine le_trans (kaOutside h hx hr hb' _ ?_ hy hd) (le_add_of_nonneg_right (by positivity))
    intro z hz
    rw [kaLPlus]
    have hz' := hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz'
    linarith only [hlocal z hz'.le,hv,hgap z hz]

theorem kaBox {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hx : x ∈ D) (u : Fin d → ℝ) (w : ℝ)
    (hw : ∀ y ∈ closure D, kaL u (y-x) ≤ F y - F x + w) :
    kaL u x - F x ≤ fenchelDual D F u ∧ fenchelDual D F u ≤ kaL u x - F x + w := by
  have hp : ((kaL u x - F x : ℝ) : EReal) ≤ fenchelDualEReal D F u := by
    rw [kaLVal, fenchelDualEReal]
    exact le_iSup₂ (f := fun y (_ : y ∈ closure D) => ((dot y u - F y : ℝ) : EReal))
      x (subset_closure hx)
  have hq : fenchelDualEReal D F u ≤ ((kaL u x - F x + w : ℝ) : EReal) := by
    unfold fenchelDualEReal
    refine iSup_le fun y => iSup_le fun hy => EReal.coe_le_coe ?_
    have hh := hw y hy
    rw [map_sub] at hh
    rw [← kaLVal]
    linarith
  have hlo := (EReal.bot_lt_coe _).trans_le hp
  have hhi := hq.trans_lt (EReal.coe_lt_top _)
  unfold fenchelDual
  exact ⟨by simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hp (EReal.coe_ne_bot _) hhi.ne,
    by simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hq hlo.ne' (EReal.coe_ne_top _)⟩

theorem kaDer {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x : Fin d → ℝ} (hx : x ∈ D) :
    HasFDerivAt (fenchelDual D F) (kaL x) (grad F x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [kaClose h hx he] with v hv
  have hh := kaBox hx _ _ hv
  rw [kaLPlus, kaLComm v x] at hh
  rw [Real.norm_eq_abs, kaExact h hx, abs_le]
  constructor <;> linarith [mul_nonneg he.le (norm_nonneg v)]

-- [REPAIR] Lemma 1, L321-345. D is nonempty to avoid an empty supremum in the conjugate and to supply an interior point for approaching the boundary. With empty D the claimed identities are vacuous.
-- [NOTE] Lemma 1. Bidual equality is on the closure. Local finite bounds give full differentiability at each gradient, independent of the real extension outside the finite locus.
theorem kaDual : claim_2 := by
  intro d D F h
  have hg (x : Fin d → ℝ) (hx : x ∈ D) : grad (fenchelDual D F) (grad F x) = x := by
    funext i
    rw [grad, (kaDer h hx).fderiv]
    exact kaLGrad x i
  refine ⟨fun _ hx => kaBi h hx, ?_, hg, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (kaDer h hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy
    rw [bregman, bregman, hg x hx, kaExact h hx, kaExact h hy,
      ← kaLVal, ← kaLVal, map_sub, map_sub, kaLComm x (grad F y), kaLComm x (grad F x)]
    ring

theorem prove_claim_2 : claim_2 := kaDual

theorem kaProj {d : ℕ} {D C : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) (hc : Convex ℝ C)
    {x : Fin d → ℝ} (hx : x ∈ D) (hx' : x ∈ C)
    {u : Fin d → ℝ}
    (hmin : ∀ z ∈ C, F x - dot x u ≤ F z - dot z u)
    {b : Fin d → ℝ} (hb : b ∈ C) :
    dot (b - x) u ≤ dot (b - x) (grad F x) := by
  let L : ℝ →ᵃ[ℝ] (Fin d → ℝ) := AffineMap.lineMap x b
  have h0 : L 0 = x := AffineMap.lineMap_apply_zero _ _
  have hd := (h.2.2.2.2.2.1.differentiableOn (by simp)).differentiableAt (h.1.mem_nhds hx)
  have hl : HasDerivAt L (b-x) 0 := AffineMap.hasDerivAt_lineMap
  have hf : HasFDerivAt F (fderiv ℝ F x) (L 0) := by rw [h0]; exact hd.hasFDerivAt
  rw [kaTDot]
  apply ge_of_tendsto (hf.comp_hasDerivAt 0 hl).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with t ht ht'
  have hp : 0 < t := ht
  have hmem : L t ∈ C := by
    rw [show L t = (1-t) • x + t • b from AffineMap.lineMap_apply_module _ _ _]
    exact hc hx' hb (sub_nonneg.mpr (le_of_lt ht')) hp.le (by ring)
  have hdot : dot (L t) u = t * dot (b-x) u + dot x u := by
    rw [show L t = t • (b-x) + x from AffineMap.lineMap_apply_module' _ _ _]
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, Finset.mul_sum]
  simp only [Function.comp_apply, zero_add, h0, smul_eq_mul, le_inv_mul_iff₀ hp]
  linarith only [hmin (L t) hmem, hdot]

def kaCSwap {n : ℕ} {B : Type} (t : Fin n) :
    ((Fin n → B) × B) ≃ ((Fin n → B) × B) :=
  Function.Involutive.toPerm (fun y : (Fin n → B) × B =>
    (Function.update y.1 t y.2, y.1 t)) (by
      intro y
      simp)

noncomputable def kaCWeight {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ) (c : A) (k : ℕ) (x : Fin n → A) : ℝ :=
  ∏ s : Fin n, if s.val < k then p s x (x s) else if x s = c then 1 else 0

theorem kaCPrefix {n : ℕ} {B : Type} (x : Fin n → B) (t : Fin n) (a : B) :
    SamePrefix t.val x (Function.update x t a) := by
  intro s hs
  exact (Function.update_of_ne (show s ≠ t from Fin.ne_of_val_ne hs.ne) _ _).symm

theorem kaCWeightSwap {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) (c : A)
    (t : Fin n) (x : Fin n → A) (a : A) :
    kaCWeight run.p c (t.val + 1) x * (if a = c then 1 else 0) =
      kaCWeight run.p c t.val (Function.update x t a) *
        run.p t (Function.update x t a) (x t) := by
  unfold kaCWeight
  rw [← prod_erase_mul _ _ (mem_univ t), ← prod_erase_mul _ (fun s =>
    if s.val < t.val then run.p s (Function.update x t a) (Function.update x t a s)
    else if Function.update x t a s = c then 1 else 0) (mem_univ t)]
  simp only [Nat.lt_succ_self, ite_true, lt_self_iff_false, ite_false, Function.update_self,
    ← run.p_nonant t _ _ (kaCPrefix x t a)]
  rw [mul_right_comm]
  congr 2
  apply prod_congr rfl
  intro s hs
  have hne := (mem_erase.mp hs).1
  have hne' : s.val ≠ t.val := fun he => hne (Fin.ext he)
  rw [Function.update_of_ne hne]
  by_cases hlt : s.val < t.val
  · rw [ite_eq_left hlt, ite_eq_left (by omega : s.val < t.val + 1)]
    rw [run.p_nonant s x (Function.update x t a)
      (fun j hj => kaCPrefix x t a j (lt_trans hj hlt))]
  · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬s.val < t.val + 1)]

theorem kaCStep {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) (c : A)
    (t : Fin n) (f : (Fin n → A) → ℝ) :
    ∑ x, kaCWeight run.p c (t.val + 1) x * f x =
      ∑ x, kaCWeight run.p c t.val x *
        ∑ a : A, run.p t x a * f (Function.update x t a) := by
  let L := fun y : (Fin n → A) × A =>
    kaCWeight run.p c (t.val + 1) y.1 * (if y.2 = c then 1 else 0) * f y.1
  let R := fun y : (Fin n → A) × A =>
    kaCWeight run.p c t.val y.1 * (run.p t y.1 y.2 * f (Function.update y.1 t y.2))
  have he : ∑ y, L y = ∑ y, R y := by
    refine Fintype.sum_equiv (kaCSwap t) L R ?_
    rintro ⟨x, a⟩
    change _ = R (Function.update x t a, x t)
    simp only [L, R, kaCWeightSwap, Function.update_idem, Function.update_eq_self, mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa [L, R, mul_sum, ite_mul] using he

theorem kaCTower {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) (c : A)
    (k : ℕ) (hk : k ≤ n) (f : (Fin n → A) → ℝ)
    (hf : ∀ x y, SamePrefix k x y → f x = f y) :
    expVal run.p f = ∑ x, kaCWeight run.p c k x * f x := by
  induction hk using Nat.decreasingInduction with
  | self =>
    simp [expVal, kaCWeight, trajProb]
  | of_succ k hk ih =>
    let t : Fin n := ⟨k, hk⟩
    rw [ih (fun x y h => hf x y (fun j hj => h j (by omega)))]
    rw [kaCStep run c t f]
    apply sum_congr rfl
    intro x _
    simp_rw [← hf x _ (kaCPrefix x t _)]
    rw [← sum_mul, run.p_sum_one, one_mul]

theorem kaCCond {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) (hA : A.Nonempty)
    (t : Fin n) (f : (Fin n → A) → ℝ) (hf : ∀ x y, SamePrefix (t.val + 1) x y → f x = f y) :
    expVal run.p f = expVal run.p (fun x => ∑ a : A, run.p t x a * f (Function.update x t a)) := by
  let c : A := ⟨hA.choose, hA.choose_spec⟩
  rw [kaCTower run c _ t.isLt f hf, kaCStep run c t f]
  symm
  apply kaCTower run c t.val t.isLt.le
  intro x y hxy
  rw [run.p_nonant t x y hxy]
  apply sum_congr rfl
  intro a _
  congr 1
  apply hf
  intro j hj
  by_cases h : j = t
  · simp [h]
  have hj' : j.val ≠ t.val := fun he => h (Fin.ext he)
  rw [Function.update_of_ne h, Function.update_of_ne h, hxy j (by omega)]

theorem kaExpOne {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) (hA : A.Nonempty) :
    (∑ traj : Fin n → A, trajProb run.p traj) = 1 := by
  let c : A := ⟨hA.choose, hA.choose_spec⟩
  have he := kaCTower run c 0 (Nat.zero_le n) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [expVal, mul_one] at he
  rw [he, sum_eq_single (fun _ => c)]
  · simp [kaCWeight]
  · intro x _ hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    apply prod_eq_zero (mem_univ j)
    simp [show x j ≠ c from hj]
  · simp

theorem kaCMean {d : ℕ} {B : Type} [Fintype B] (p : B → ℝ) (u : B → Fin d → ℝ)
    (w : Fin d → ℝ) :
    ∑ a, p a * dot (u a) w = dot (∑ a, p a • u a) w := by
  simp only [dot, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
  rw [sum_comm]

theorem kaCComm {d : ℕ} (u v : Fin d → ℝ) : dot u v = dot v u := by
  unfold dot
  apply sum_congr rfl
  exact fun _ _ => mul_comm _ _

theorem kaExpEq {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) (hA : A.Nonempty)
    (b : Fin d → ℝ) (t : Fin n) :
    expVal run.p (fun traj => dot (traj t).val (run.z t traj) - dot b (run.z t traj)) =
    expVal run.p (fun traj => dot (run.x t traj - b) (run.zHat t traj)) := by
  rw [kaCCond run hA t _ (by
    intro x y h
    rw [h t (Nat.lt_succ_self _), run.z_adv.1 t x y (fun j hj => h j (by omega))])]
  symm
  rw [kaCCond run hA t _ (by
    intro x y h
    rw [run.zHat_nonant t x y h, run.x_nonant t x y (fun j hj => h j (by omega))])]
  congr 1
  funext x
  simp_rw [← run.x_nonant t _ _ (kaCPrefix x t _), ← run.z_adv.1 t _ _ (kaCPrefix x t _),
    Function.update_self, mul_sub, kaCComm (run.x t x - b)]
  rw [kaCMean, run.zHat_unbiased, sum_sub_distrib, kaCMean, run.p_mean, ← sum_mul,
    run.p_sum_one, one_mul, kaCComm (run.z t x)]
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem kaPyth {d : ℕ} {D C : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) (hc : Convex ℝ C)
    {x w b : Fin d → ℝ} (hx : x ∈ D) (hx' : x ∈ C) (hw : w ∈ D)
    (hmin : ∀ y ∈ C, bregman F x w ≤ bregman F y w) (hb : b ∈ C) :
    bregman F b x ≤ bregman F b w := by
  have ho := kaProj h hc hx hx' (u := grad F w) (by
    intro y hy
    have hp := hmin y hy
    simp only [bregman, ← kaLVal, map_sub] at hp
    rw [← kaLVal, ← kaLVal]
    linarith) hb
  have ht := kaTangent h hw (subset_closure hx)
  simp only [bregman, ← kaLVal, map_sub] at *
  linarith

theorem kaStep {d : ℕ} {D : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ}
    (h : IsLegendre D F) {x w : Fin d → ℝ} (hx : x ∈ D) (hw : w ∈ D)
    {η : ℝ} {v : Fin d → ℝ} (hw' : grad F w = grad F x - η • v)
    (b : Fin d → ℝ) :
    η * dot (x-b) v -
      bregman (fenchelDual D F) (grad F x - η • v) (grad F x) =
      bregman F b x - bregman F b w := by
  rw [← hw', ← (kaDual d D F h).2.2.2 x hx w hw]
  simp only [bregman, hw', dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sub_mul,
    sum_sub_distrib, mul_sum]
  ring_nf

theorem kaPath {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) (hA : A.Nonempty)
    (hn : 1 ≤ n) (h : IsLegendre D F) (hsub : (A : Set (Fin d → ℝ)) ⊆ closure D)
    (b : Fin d → ℝ) (hb : b ∈ A) (tr : Fin n → A) :
    ∑ t : Fin n, (η * dot (run.x t tr - b) (run.zHat t tr) -
      bregman (fenchelDual D F) (grad F (run.x t tr) - η • run.zHat t tr)
        (grad F (run.x t tr))) ≤
      A.sup' hA F - F (run.x ⟨0, hn⟩ (fun _ => ⟨hA.choose, hA.choose_spec⟩)) := by
  have hconv := convex_convexHull ℝ (A : Set (Fin d → ℝ))
  have hbc := subset_convexHull ℝ (A : Set (Fin d → ℝ)) (show b ∈ (A : Set (Fin d → ℝ)) from hb)
  let B : ℕ → ℝ := fun i => if hi : i < n then bregman F b (run.x ⟨i,hi⟩ tr) else 0
  refine le_trans (b := ∑ t : Fin n, (B t.val - B (t.val+1))) ?_ ?_
  · refine sum_le_sum fun t _ => ?_
    obtain ⟨w,hw,hw'⟩ := run.consistent t tr
    rw [kaStep h (run.x_mem t tr).2 hw hw']
    apply sub_le_sub
    · simp [B]
    · unfold B
      split
      · rename_i ht
        exact kaPyth h hconv (run.x_mem _ tr).2 (run.x_mem _ tr).1 hw
          (run.x_step_proj t ht tr w hw hw') hbc
      · exact sub_nonneg.mpr (kaTangent h hw (hsub hb))
  · rw [Fin.sum_univ_eq_sum_range (fun i => B i - B (i+1)), sum_range_sub']
    have hp := kaProj h hconv (run.x_mem ⟨0,hn⟩ tr).2 (run.x_mem _ tr).1 (u := 0)
      (by intro y hy; simpa [dot] using run.x_init_min hn tr y hy) hbc
    have h0 : 0 ≤ dot (b-run.x ⟨0,hn⟩ tr) (grad F (run.x ⟨0,hn⟩ tr)) := by simpa [dot] using hp
    have he := run.x_nonant ⟨0,hn⟩ tr (fun _ => ⟨hA.choose, hA.choose_spec⟩)
      (fun _ ht => by simp at ht)
    rw [← he]
    simp only [B, dite_eq_left (show 0 < n from hn), lt_self_iff_false, not_false_eq_true,
      dite_eq_right, sub_zero, bregman]
    linarith only [h0, (le_sup' F hb : F b ≤ A.sup' hA F)]

theorem kaAverage {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) (hA : A.Nonempty)
    (g : Fin n → (Fin n → A) → ℝ) (C : ℝ)
    (hg : ∀ tr, (∑ t, g t tr) ≤ C) : ∑ t, expVal run.p (g t) ≤ C := by
  unfold expVal
  rw [sum_comm]
  calc
    _ ≤ ∑ tr, trajProb run.p tr * C := by
      refine sum_le_sum fun tr _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hg tr) (prod_nonneg fun t _ => run.p_nonneg t tr _)
    _ = C := by rw [← sum_mul, kaExpOne run hA, one_mul]

-- [REPAIR] Theorems 2 and 4, L85-94, L377-383. A is nonempty to sample an action and take extrema. We require n ≥ 1 because the bound evaluates x₁ and uses a first round.
-- [REPAIR] Theorems 2 and 4, L321-330, L390-397. Iterates belong to D because the update requires gradients there. This also supplies a point of D, avoiding an empty conjugate supremum.
-- [REPAIR] Theorem 2, L347-350. We prove a stronger implication using consistency only at visited iterates, which suffices to define each update. The printed assumption implies this at every feasible iterate.
-- [REPAIR] Theorems 2 and 4, L89-101. For a fixed strategy earlier draws determine past losses recursively. Allowing all nonanticipating policies on such histories covers each feedback restriction.
-- [REPAIR] Theorem 2, L415-441. No projection after the last round is required, because the remaining divergence is nonnegative before projection. Thus the proof applies even without a stored final projection.
theorem kaRegret : claim_3 := by
  intro d m n A hA hn _ D F η hη h hsub run
  unfold osmdRegret
  obtain ⟨b,hb,he⟩ := exists_mem_eq_inf' hA
    (fun a => expVal run.p (fun tr => ∑ t : Fin n, dot a (run.z t tr)))
  rw [he]
  let g := fun t tr => bregman (fenchelDual D F)
    (grad F (run.x t tr) - η • run.zHat t tr) (grad F (run.x t tr))
  have hu := kaAverage run hA
    (fun t tr => η * dot (run.x t tr - b) (run.zHat t tr) - g t tr)
    _ (kaPath run hA hn h hsub b hb)
  have ht (t : Fin n) :
      expVal run.p (fun tr => η * dot (run.x t tr - b) (run.zHat t tr) - g t tr) =
      η * expVal run.p (fun tr => dot (tr t).val (run.z t tr) - dot b (run.z t tr)) -
        expVal run.p (g t) := by
    rw [kaExpEq run hA]
    simp only [expVal, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]
  simp_rw [ht] at hu
  rw [sum_sub_distrib, ← mul_sum] at hu
  have hswap : (∑ t : Fin n,
      expVal run.p (fun tr => dot (tr t).val (run.z t tr) - dot b (run.z t tr))) =
      expVal run.p (fun tr => ∑ t : Fin n, dot (tr t).val (run.z t tr)) -
        expVal run.p (fun tr => ∑ t : Fin n, dot b (run.z t tr)) := by
    unfold expVal
    rw [sum_comm, ← sum_sub_distrib]
    exact sum_congr rfl fun tr _ => by rw [← mul_sum, sum_sub_distrib, mul_sub]
  rw [hswap] at hu
  rw [div_mul_eq_mul_div, one_mul, ← add_div, le_div_iff₀ hη]
  unfold g at hu
  linarith only [hu]

theorem prove_claim_3 : claim_3 := kaRegret

theorem kaPBot (a : Option ℝ) : ∀ᶠ x in atBot, x ∈ potDom a := by
  cases a with
  | none => exact Eventually.of_forall (fun _ => Set.mem_univ _)
  | some t => exact eventually_lt_atBot t

theorem kaPBij (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ) :
    StrictMonoOn ψ (potDom a) ∧ Set.BijOn ψ (potDom a) (Set.Ioi 0) := by
  obtain ⟨hcv, hcd, hp, hd, hlo, hhi, _⟩ := h
  have hm : StrictMonoOn ψ (potDom a) :=
    strictMonoOn_of_deriv_pos hcv.1 hcd.continuousOn fun x hx => hd x (interior_subset hx)
  have : (potLimFilter a).NeBot := by cases a <;> unfold potLimFilter <;> infer_instance
  have hu : potLimFilter a ≤ 𝓟 (potDom a) := by
    cases a with
    | none => simp [potLimFilter, potDom]
    | some t => exact inf_le_right
  exact ⟨hm, hp, hm.injOn, hcv.1.isPreconnected.intermediate_value_Ioi
    (le_principal_iff.mpr (kaPBot a)) hu hcd.continuousOn hlo hhi⟩

theorem kaPInv (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ) :
    StrictMonoOn (potInv a ψ) (Set.Ioi 0) ∧ ContinuousOn (potInv a ψ) (Set.Ioi 0) := by
  obtain ⟨hm, hb⟩ := kaPBij a ψ h
  have hback : Set.MapsTo (potInv a ψ) (Set.Ioi 0) (potDom a) := hb.surjOn.mapsTo_invFunOn
  have hr : Set.RightInvOn (potInv a ψ) ψ (Set.Ioi 0) := hb.surjOn.rightInvOn_invFunOn
  constructor
  · intro x hx y hy hxy
    apply (hm.lt_iff_lt (hback hx) (hback hy)).mp
    rwa [hr hx, hr hy]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := hb.surjOn hx
    have ho : IsOpen (potDom a) := by cases a; exact isOpen_univ; exact isOpen_Iio
    have hd := (h.2.1.contDiffAt (ho.mem_nhds hu)).hasStrictDerivAt_deriv one_ne_zero
    have he : ∀ᶠ z in 𝓝 u, potInv a ψ (ψ z) = z := by
      filter_upwards [ho.mem_nhds hu] with z hz
      exact hb.injOn.leftInvOn_invFunOn hz
    exact (hd.to_local_left_inverse (h.2.2.2.1 u hu).ne' he).hasDerivAt.continuousAt.continuousWithinAt

noncomputable def kaPPrim (a : Option ℝ) (ψ : ℝ → ℝ) (x : ℝ) :=
  ∫ s in (0 : ℝ)..x, potInv a ψ s

theorem kaPInt (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ) (x : ℝ) (hx : 0 ≤ x) :
    IntervalIntegrable (potInv a ψ) MeasureTheory.volume 0 x := by
  have hc := (kaPInv a ψ h).2
  have h1 : IntervalIntegrable (potInv a ψ) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact MeasureTheory.Integrable.mono' h.2.2.2.2.2.2
      ((hc.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall fun z => by simp only [Real.norm_eq_abs, le_refl])
  rcases le_total x 1 with hle | hge
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).mono_set
      (Set.Ioc_subset_Ioc_right hle)
  · exact h1.trans (ContinuousOn.intervalIntegrable_of_Icc hge
      (hc.mono fun z hz => zero_lt_one.trans_le hz.1))

theorem kaPDer (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (kaPPrim a ψ) (potInv a ψ x) x := by
  have hc := (kaPInv a ψ h).2
  exact intervalIntegral.integral_hasDerivAt_right (kaPInt a ψ h x hx.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (isOpen_Ioi.mem_nhds hx))

theorem kaPCts (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ) :
    ContinuousOn (kaPPrim a ψ) (Set.Ici 0) := by
  intro x hx
  have hx' : 0 ≤ x := hx
  have hle : 0 ≤ x+1 := by linarith
  have hc := intervalIntegral.continuousOn_primitive_interval' (kaPInt a ψ h _ hle)
    (a := 0) Set.left_mem_uIcc
  rw [Set.uIcc_of_le hle] at hc
  refine (hc x ⟨hx', by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show x < x+1 by linarith))] with z hz hz'
  exact ⟨hz, le_of_lt hz'⟩

theorem kaPC1 (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ) :
    ContDiffOn ℝ 1 (kaPPrim a ψ) (Set.Ioi 0) := by
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
  refine ⟨fun x hx => (kaPDer a ψ h x hx).differentiableAt.differentiableWithinAt,
    (kaPInv a ψ h).2.congr ?_⟩
  intro x hx
  rw [derivWithin_of_isOpen isOpen_Ioi hx, (kaPDer a ψ h x hx).deriv]

theorem kaPStrict (d : ℕ) (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ) :
    StrictConvexOn ℝ (posOrthant d) (potF a ψ) := by
  have hc : StrictConvexOn ℝ (Set.Ioi 0) (kaPPrim a ψ) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) (kaPC1 a ψ h).continuousOn ?_
    rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(kaPDer a ψ h x hx).deriv, (kaPDer a ψ h y hy).deriv]
    exact (kaPInv a ψ h).1 hx hy hxy
  constructor
  · intro x hx y hy α β hα hβ he i
    exact hc.1 (hx i) (hy i) hα hβ he
  · intro x hx y hy hxy α β hα hβ he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    unfold potF
    rw [Finset.smul_sum, Finset.smul_sum, ← sum_add_distrib]
    refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
    · exact hc.convexOn.2 (hx i) (hy i) hα.le hβ.le he
    · exact hc.2 (hx j) (hy j) hj hα hβ he

theorem kaPGrad (d : ℕ) (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ)
    (x : Fin d → ℝ) (hx : x ∈ posOrthant d) :
    grad (potF a ψ) x = fun i => potInv a ψ (x i) := by
  have hd : HasFDerivAt (potF a ψ)
      (∑ i : Fin d, potInv a ψ (x i) •
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) x := by
    unfold potF
    refine HasFDerivAt.fun_sum (fun i _ => ?_)
    exact (kaPDer a ψ h (x i) (hx i)).comp_hasFDerivAt x
      (f := fun z : Fin d → ℝ => z i) (hasFDerivAt_apply (𝕜 := ℝ) i x)
  funext i
  rw [grad, hd.fderiv]
  simp [Pi.single_apply]

theorem kaPBoundary (d : ℕ) (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ)
    (x₀ : Fin d → ℝ) (h₀ : x₀ ∉ posOrthant d) :
    Tendsto (fun x => ‖grad (potF a ψ) x‖) (𝓝[posOrthant d] x₀) atTop := by
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬∀ i, 0 < x₀ i from h₀)
  have hlim : Tendsto (fun x : Fin d → ℝ => x i) (𝓝[posOrthant d] x₀) (𝓝 (x₀ i)) :=
    (continuous_apply i).continuousWithinAt
  obtain ⟨hm, hb⟩ := kaPBij a ψ h
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨t, ht, htb⟩ := ((kaPBot a).and (eventually_lt_atBot (-b))).exists
  have hlt : x₀ i < ψ t := (not_lt.mp hi).trans_lt (h.2.2.1 t ht)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hlt)] with x hx hxi
  have hsmall : potInv a ψ (x i) < t := by
    apply (hm.lt_iff_lt (hb.surjOn.mapsTo_invFunOn (hx i)) ht).mp
    rwa [hb.surjOn.rightInvOn_invFunOn (hx i)]
  refine le_trans ?_ (norm_le_pi_norm (grad (potF a ψ) x) i)
  rw [kaPGrad d a ψ h x hx, Real.norm_eq_abs]
  exact (show b ≤ -potInv a ψ (x i) by linarith only [hsmall, htb]).trans (neg_le_abs _)

theorem kaPot (d : ℕ) (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ) :
    IsLegendre (posOrthant d) (potF a ψ) ∧
    dualDomain (posOrthant d) (potF a ψ) = {u : Fin d → ℝ | ∀ i, u i ∈ potDom a} ∧
    ∀ u : Fin d → ℝ, (∀ i, u i ∈ potDom a) →
      (fun i => ψ (u i)) ∈ posOrthant d ∧ grad (potF a ψ) (fun i => ψ (u i)) = u := by
  have hb := (kaPBij a ψ h).2
  have hinv (u : Fin d → ℝ) (hu : ∀ i, u i ∈ potDom a) :
      (fun i => ψ (u i)) ∈ posOrthant d ∧ grad (potF a ψ) (fun i => ψ (u i)) = u := by
    have hp : (fun i => ψ (u i)) ∈ posOrthant d := fun i => hb.mapsTo (hu i)
    refine ⟨hp, ?_⟩
    rw [kaPGrad d a ψ h _ hp]
    exact funext fun i => hb.injOn.leftInvOn_invFunOn (hu i)
  refine ⟨?_, ?_, hinv⟩
  · have hc := kaPStrict d a ψ h
    refine ⟨?_, hc.1, ⟨fun _ => 1, fun _ => zero_lt_one⟩, ?_, hc, ?_,
      fun x hx => kaPBoundary d a ψ h x hx.2⟩
    · rw [show posOrthant d = ⋂ i : Fin d, {x : Fin d → ℝ | 0 < x i} by
        ext x; simp [posOrthant]]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    · unfold potF
      refine continuousOn_finsetSum univ fun i _ => ?_
      refine (kaPCts a ψ h).comp (continuous_apply i).continuousOn ?_
      exact closure_minimal (fun x hx => (hx i).le) (isClosed_Ici.preimage (continuous_apply i))
    · unfold potF
      refine ContDiffOn.sum fun i _ => ?_
      exact (kaPC1 a ψ h).comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i).contDiffOn
        (fun x hx => hx i)
  · ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [kaPGrad d a ψ h x hx]
      exact fun i => hb.surjOn.mapsTo_invFunOn (hx i)
    · exact fun hu => ⟨fun i => ψ (u i), hinv u hu⟩

theorem kaGDot {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x z : Fin d → ℝ) :
    fderiv ℝ F x z = dot z (grad F x) := by
  have hz : z = ∑ i : Fin d, z i • (Pi.single i 1 : Fin d → ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = fderiv ℝ F x (∑ i : Fin d, z i • (Pi.single i 1 : Fin d → ℝ)) :=
      congrArg (fderiv ℝ F x) hz
    _ = _ := by simp [map_sum, dot, grad]

theorem kaGTangent {a : Option ℝ} {ψ : ℝ → ℝ} (h : IsPotential a ψ)
    {x y : ℝ} (hx : x ∈ potDom a) (hy : y ∈ potDom a) (hxy : x ≤ y) :
    ψ y + deriv ψ y * (x - y) ≤ ψ x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hd := differentiableAt_of_deriv_ne_zero (h.2.2.2.1 y hy).ne'
  have hs := h.1.slope_le_deriv hx hy hlt hd
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs
  linarith

theorem prove_claim_5 : claim_5 := by
  intro d a ψ h
  obtain ⟨hleg, hdom, hpot⟩ := kaPot d a ψ h
  refine ⟨hleg, hdom, ?_⟩
  intro u v hu hv huv
  let F := fenchelDual (posOrthant d) (potF a ψ)
  obtain ⟨_, hdiff, hg, _⟩ := kaDual d _ _ hleg
  have hgrad (w : Fin d → ℝ) (hw : ∀ i, w i ∈ potDom a) :
      grad F w = fun i => ψ (w i) := by
    obtain ⟨hp, he⟩ := hpot w hw
    have hgw := hg _ hp
    rw [he] at hgw
    exact hgw
  rw [hdom] at hdiff
  have hopen : IsOpen {w : Fin d → ℝ | ∀ i, w i ∈ potDom a} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite (fun i => ?_)
    have ho : IsOpen (potDom a) := by
      cases a
      · exact isOpen_univ
      · exact isOpen_Iio
    exact ho.preimage (continuous_apply i)
  let z := u - v
  let w := fun t : ℝ => v + t • z
  have hw (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin d) : w t i ∈ potDom a := by
    have hm := h.1.1 (hv i) (hu i) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hm using 1
    simp only [w, z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  let L := dot z (grad F v)
  let Q := ∑ i : Fin d, deriv ψ (v i) * (u i - v i) ^ 2
  let g := fun t : ℝ => F (w t) - t * L - t ^ 2 * (Q / 2)
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt g (dot z (grad F (w t)) - L - t * Q) t := by
    have hwt : HasDerivAt w z t := by
      simpa only [w, one_smul] using ((hasDerivAt_id' t).smul_const z).const_add v
    have hft : DifferentiableAt ℝ F (w t) :=
      hdiff.differentiableAt (hopen.mem_nhds (hw t ht))
    have hf := hft.hasFDerivAt.comp_hasDerivAt t hwt
    rw [kaGDot] at hf
    convert (hf.sub ((hasDerivAt_id' t).mul_const L)).sub
      (((hasDerivAt_id' t).pow 2).mul_const (Q / 2)) using 1
    · rfl
    · norm_num
      ring
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hder t ht').deriv, sub_nonpos]
    unfold L Q
    rw [hgrad _ (hw t ht'), hgrad _ hv, dot, dot, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hz : z i ≤ 0 := sub_nonpos.mpr (huv i)
    have hwv : w t i ≤ v i :=
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht'.1 hz)
    have hp := mul_le_mul_of_nonpos_left (kaGTangent h (hw t ht' i) (hv i) hwv) hz
    simp only [w, z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hp ⊢
    linarith
  have hend := hanti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : w 0 = v := by simp [w]
  have h1 : w 1 = u := by simp [w, z]
  simp only [g, h0, h1, one_mul, zero_mul, one_pow, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at hend
  change F u - F v - L ≤ (1 / 2 : ℝ) * Q
  linarith

theorem kbIValue (q : ℝ) (hq : 1 < q) (s : ℝ) (hs : 0 < s) :
    potInv (some 0) (infPotential q) s = -(s ^ (-(1/q))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hmul : -(1/q) * (-q) = 1 := by field_simp
  have hp : ∃ t ∈ potDom (some 0), infPotential q t = s := by
    refine ⟨-(s ^ (-(1/q))), neg_lt_zero.mpr (Real.rpow_pos_of_pos hs _), ?_⟩
    rw [infPotential, neg_neg, ← Real.rpow_mul hs.le, hmul, Real.rpow_one]
  let t := potInv (some 0) (infPotential q) s
  have ht : t < 0 := Function.invFunOn_mem hp
  have he : (-t) ^ (-q) = s := Function.invFunOn_eq hp
  calc
    t = -(((-t) ^ (-q)) ^ (-(1/q))) := by
      rw [← Real.rpow_mul (neg_nonneg.mpr ht.le), mul_comm (-q), hmul, Real.rpow_one, neg_neg]
    _ = _ := by rw [he]

theorem kbIDer (q x : ℝ) (hx : x < 0) :
    deriv (infPotential q) x = q * (-x) ^ (-q - 1) := by
  have hd := ((hasDerivAt_id' x).neg.rpow_const (p := -q)
    (Or.inl (neg_pos.mpr hx).ne')).deriv
  change deriv (infPotential q) x = -1 * -q * (-x) ^ (-q - 1) at hd
  rw [hd, neg_mul_neg, one_mul]

theorem kbIExp (q : ℝ) (hq : 1 < q) : -1 < -(1/q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  exact neg_lt_neg ((div_lt_one hq0).mpr hq)

theorem kbInf (q : ℝ) (hq : 1 < q) : IsPotential (some 0) (infPotential q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hc : ContDiffOn ℝ 1 (infPotential q) (Set.Iio 0) :=
    contDiffOn_id.neg.rpow_const_of_ne (fun x hx => (neg_pos.mpr hx).ne')
  refine ⟨?_, hc, fun x hx => Real.rpow_pos_of_pos (neg_pos.mpr hx) _, ?_, ?_, ?_, ?_⟩
  · refine MonotoneOn.convexOn_of_deriv (convex_Iio _) hc.continuousOn
      ((hc.differentiableOn one_ne_zero).mono interior_subset) ?_
    rw [isOpen_Iio.interior_eq]
    intro x hx y hy hxy
    rw [kbIDer q x hx, kbIDer q y hy]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (neg_pos.mpr hy) (neg_le_neg hxy) (by linarith)) hq0.le
  · intro x hx
    rw [kbIDer q x hx]
    exact mul_pos hq0 (Real.rpow_pos_of_pos (neg_pos.mpr hx) _)
  · exact (tendsto_rpow_neg_atTop hq0).comp tendsto_neg_atBot_atTop
  · have hn : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [neg_zero] using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Iio (0:ℝ)) (continuous_neg.tendsto (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact neg_pos.mpr (show x < 0 from hx)
    exact (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hq0)).comp hn
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (kbIExp q hq))
    refine hi.congr_fun ?_ measurableSet_Ioc
    intro s hs
    dsimp only
    rw [kbIValue q hq s hs.1, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]

theorem kbInv (q : ℝ) (hq : 1 < q) (s : ℝ) (hs : 0 < s) :
    deriv (potInv (some 0) (infPotential q)) s = (1/q) * s ^ (-1 - 1/q) := by
  have he : potInv (some 0) (infPotential q) =ᶠ[𝓝 s] -(fun z : ℝ => z ^ (-(1/q))) := by
    filter_upwards [lt_mem_nhds hs] with z hz
    exact kbIValue q hq z hz
  rw [he.deriv_eq, (Real.hasDerivAt_rpow_const (p := -(1/q)) (Or.inl hs.ne')).neg.deriv]
  rw [show -(1/q)-1 = -1-1/q by ring]
  ring

theorem kbPotF {d : ℕ} (q : ℝ) (hq : 1 < q) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    potF (some 0) (infPotential q) x = -(q/(q-1)) * ∑ i, (x i) ^ (1 - 1/q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q-1 := sub_pos.mpr hq
  have he : 0 < 1-1/q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  rw [potF, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∫ s in (0:ℝ)..(x i), -(s ^ (-(1/q))) := by
      apply intervalIntegral.integral_congr_ae
      rw [Set.uIoc_of_le (hx i)]
      exact Eventually.of_forall fun s hs => kbIValue q hq s hs.1
    _ = _ := by
      rw [intervalIntegral.integral_neg, integral_rpow (Or.inl (kbIExp q hq)),
        show -(1/q)+1 = 1-1/q by ring, Real.zero_rpow he.ne', sub_zero]
      field_simp

theorem kbJensen {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℝ) (hm : 0 < m) (h : ∑ i, x i = m)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∑ i, (x i) ^ p ≤ m ^ p * (d:ℝ) ^ (1-p) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hw : ∑ _i : Fin d, (1 / (d:ℝ)) = 1 := by simp [hd'.ne']
  have hj := (Real.concaveOn_rpow hp.le hp'.le).le_map_sum (p := x)
    (fun _ _ => by positivity) hw (fun i _ => hx i)
  simp only [smul_eq_mul, ← Finset.sum_div, h, one_div, inv_mul_eq_div] at hj
  calc
    _ ≤ (m / d)^p * d := (div_le_iff₀ hd').mp hj
    _ = _ := by rw [Real.div_rpow hm.le hd'.le, Real.rpow_sub hd', Real.rpow_one]; ring

theorem kbOpt (m d n q : ℝ) (hm : 0 < m) (hd : 0 < d) (hn : 0 < n) (hq : 1 < q) :
    let η : ℝ := Real.sqrt ((2 / (q - 1)) * (m ^ (1 - 2 / q) / d ^ (1 - 2 / q)) * (1 / n))
    (q / (q-1) * (m ^ (1 - 1/q) * d ^ (1/q))) / η +
      (η/2) * (n * (q * (m ^ (1/q) * d ^ (1 - 1/q)))) ≤
      q * Real.sqrt ((2 / (q - 1)) * m * d * n) := by
  intro η
  let A := m ^ (1 - 1/q) * d ^ (1/q)
  let B := m ^ (1/q) * d ^ (1 - 1/q)
  let C := m ^ (1 - 2 / q) / d ^ (1 - 2 / q)
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  have hη : 0 < η := by unfold η; positivity
  have hη2 : η^2 = 2/(q-1)*C*(1/n) := Real.sq_sqrt (by positivity)
  have hab : A*B = m*d := by
    unfold A B
    rw [mul_mul_mul_comm, ← Real.rpow_add hm, ← Real.rpow_add hd,
      sub_add_cancel, add_sub_cancel, Real.rpow_one, Real.rpow_one]
  have hcb : C*B = A := by
    unfold A B C
    rw [show m^(1-2/q) / d^(1-2/q) * (m^(1/q) * d^(1-1/q)) =
      (m^(1-2/q) * m^(1/q)) * (d^(1-1/q) / d^(1-2/q)) by ring,
      ← Real.rpow_add hm, ← Real.rpow_sub hd, show 1-2/q+1/q = 1-1/q by ring,
      show 1-1/q-(1-2/q) = 1/q by ring]
  have ha : (2/(q-1))*A = η^2*n*B := by
    rw [hη2, ← hcb]
    field_simp
  have hr : η*n*B = Real.sqrt ((2 / (q - 1)) * m * d * n) := by
    have hs : (η*n*B)^2 = (2 / (q - 1)) * m * d * n := by
      calc
        _ = (η^2*n*B)*B*n := by ring
        _ = _ := by rw [← ha, mul_assoc (2/(q-1)), hab]; ring
    rw [← hs, Real.sqrt_sq (by positivity)]
  change (q / (q-1) * A) / η + (η/2) * (n * (q * B)) ≤ _
  calc
    _ = q/2 * ((2/(q-1))*A) / η + (η/2) * (n * (q * B)) := by ring
    _ = q * (η*n*B) := by rw [ha]; field_simp; ring
    _ ≤ _ := by rw [hr]

theorem kbMMean {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η)
    (t : Fin n) (tr : Fin n → A) (i : Fin d) :
    ∑ a : A, run.p t tr a * a.val i = run.x t tr i := by
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (run.p_mean t tr) i

theorem kbSum {d n m : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η)
    (ha : IsCombinatorialSet m A) (t : Fin n) (tr : Fin n → A) :
    ∑ i, run.x t tr i = (m:ℝ) := by
  simp_rw [← kbMMean run t tr]
  rw [sum_comm]
  simp_rw [← mul_sum, fun a : A => (ha.2 a.val a.property).2]
  rw [← sum_mul, run.p_sum_one, one_mul]

theorem kbMCalc {q x z : ℝ} (hq : 1 < q) (hx : 0 < x) (hz : 0 ≤ z ∧ z ≤ 1) :
    (z / x) ^ 2 / ((1 / q) * x ^ (-1 - 1 / q)) * x ≤ q * x ^ (1 / q) := by
  have hq' : 0 < q := by linarith
  have hx' : 0 < x ^ (1 / q) := Real.rpow_pos_of_pos hx _
  calc
    _ = z ^ 2 * (q * x ^ (1 / q)) := by
      rw [Real.rpow_sub hx, Real.rpow_neg hx.le, Real.rpow_one]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by nlinarith [hz.1, hz.2])

theorem kbMPoint {d n m : ℕ} {A : Finset (Fin d → ℝ)}
    (ha : IsCombinatorialSet m A) (q : ℝ) (hq : 1 < q)
    {η : ℝ} (run : OSMDRun (n := n) A (posOrthant d) (potF (some 0) (infPotential q)) η)
    (hz : IsSemiBanditEstimate run) (t : Fin n) (tr : Fin n → A) (i : Fin d) :
    (∑ a : A, run.p t tr a * ((run.zHat t (Function.update tr t a) i) ^ 2 /
        deriv (potInv (some 0) (infPotential q)) (run.x t (Function.update tr t a) i))) ≤
      q * run.x t tr i ^ (1 / q) := by
  have hx : 0 < run.x t tr i := (run.x_mem t tr).2 i
  simp_rw [hz t _ i, ← run.z_adv.1 t _ _ (kaCPrefix tr t _),
    ← run.x_nonant t _ _ (kaCPrefix tr t _), Function.update_self, kbInv q hq _ hx]
  refine le_trans (le_of_eq ?_) (kbMCalc hq hx (run.z_adv.2 t tr i))
  conv_rhs =>
    arg 2
    rw [← kbMMean run t tr i]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rcases (ha.2 a.val a.property).1 i with hi | hi
  · simp [hi]
  · simp [hi, mul_comm]

theorem kbMoment {d n m : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (hd : 1 ≤ d)
    (hm : 1 ≤ m) (ha : IsCombinatorialSet m A) (q : ℝ) (hq : 1 < q)
    {η : ℝ} (run : OSMDRun (n := n) A (posOrthant d) (potF (some 0) (infPotential q)) η)
    (hz : IsSemiBanditEstimate run) (t : Fin n) :
    ∑ i : Fin d, expVal run.p (fun tr =>
        (run.zHat t tr i)^2 / deriv (potInv (some 0) (infPotential q)) (run.x t tr i)) ≤
      q * ((m:ℝ) ^ (1/q) * (d:ℝ) ^ (1-1/q)) := by
  let f := fun (i : Fin d) (tr : Fin n → A) =>
    (run.zHat t tr i)^2 / deriv (potInv (some 0) (infPotential q)) (run.x t tr i)
  have hf (i : Fin d) (x y : Fin n → A) (h : SamePrefix (t.val + 1) x y) : f i x = f i y := by
    unfold f
    rw [run.zHat_nonant t x y h, run.x_nonant t x y (fun j hj => h j (by omega))]
  change ∑ i, expVal run.p (f i) ≤ _
  simp_rw [fun i => kaCCond run hA t (f i) (hf i)]
  unfold expVal
  rw [sum_comm]
  let K := q * ((m:ℝ) ^ (1/q) * (d:ℝ) ^ (1-1/q))
  suffices h : ∀ tr : Fin n → A,
      (∑ i, ∑ a : A, run.p t tr a * f i (Function.update tr t a)) ≤ K by
    calc
      _ ≤ ∑ tr, trajProb run.p tr * K := by
        apply sum_le_sum
        intro tr _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h tr) (prod_nonneg fun j _ => run.p_nonneg j tr _)
      _ = _ := by rw [← sum_mul, kaExpOne run hA, one_mul]
  intro tr
  have hp : 0 < q := by linarith
  refine le_trans (sum_le_sum (fun i _ => kbMPoint ha q hq run hz t tr i)) ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact kbJensen hd (run.x t tr) (fun i => ((run.x_mem t tr).2 i).le)
    m (by exact_mod_cast hm) (kbSum run ha t tr) (1/q) (by positivity)
      ((div_lt_iff₀ hp).mpr (by simpa using hq))

theorem kbRecip (a : Option ℝ) (ψ : ℝ → ℝ) (h : IsPotential a ψ)
    (x : ℝ) (hx : 0 < x) :
    deriv ψ (potInv a ψ x) = (deriv (potInv a ψ) x)⁻¹ := by
  have hb := (kaPBij a ψ h).2
  obtain ⟨u,hu,rfl⟩ := hb.surjOn (show x ∈ Set.Ioi 0 from hx)
  have ho : IsOpen (potDom a) := by cases a; exact isOpen_univ; exact isOpen_Iio
  have hd := (h.2.1.contDiffAt (ho.mem_nhds hu)).hasStrictDerivAt_deriv one_ne_zero
  have he : ∀ᶠ z in 𝓝 u, potInv a ψ (ψ z) = z := by
    filter_upwards [ho.mem_nhds hu] with z hz
    exact hb.injOn.leftInvOn_invFunOn hz
  rw [(hd.to_local_left_inverse (h.2.2.2.1 u hu).ne' he).hasDerivAt.deriv,
    inv_inv, show potInv a ψ (ψ u) = u from hb.injOn.leftInvOn_invFunOn hu]

theorem kbBinary {d m : ℕ} {A : Finset (Fin d → ℝ)} (ha : IsCombinatorialSet m A)
    {x : Fin d → ℝ} (hx : x ∈ A) (i : Fin d) : 0 ≤ x i :=
  ((ha.2 x hx).1 i).elim (fun h => h.ge) (fun h => h.symm ▸ zero_le_one)

theorem kbGeneral :
  ∀ (d m n : ℕ) (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
    1 ≤ d → 1 ≤ m → m ≤ d → ∀ (hn : 1 ≤ n), IsCombinatorialSet m A →
    ∀ (a : Option ℝ) (ψ : ℝ → ℝ), IsPotential a ψ →
    ∀ (η : ℝ), 0 < η →
      ∀ (run : OSMDRun (n := n) A (posOrthant d) (potF a ψ) η),
        (∀ t traj i, 0 ≤ run.zHat t traj i) →
        osmdRegret hA run.p run.z ≤
          (A.sup' hA (potF a ψ) -
            potF a ψ (run.x ⟨0, by omega⟩ (fun _ => ⟨hA.choose, hA.choose_spec⟩))) / η +
          (η / 2) * ∑ t : Fin n, ∑ i : Fin d,
            expVal run.p (fun traj =>
              (run.zHat t traj i) ^ 2 / deriv (potInv a ψ) (run.x t traj i)) := by
  intro d m n A hA hd hm hmd hn ha a ψ h η hη run hz
  obtain ⟨hleg,hdom,hbd⟩ := prove_claim_5 d a ψ h
  have hsub : (A : Set (Fin d → ℝ)) ⊆ closure (posOrthant d) := by
    have hp : posOrthant d = Set.univ.pi (fun _ : Fin d => Set.Ioi (0:ℝ)) := by
      ext x; simp [posOrthant, Set.mem_pi]
    rw [hp, closure_pi_set]
    intro x hx i _
    rw [closure_Ioi]
    exact kbBinary ha hx i
  refine le_trans (kaRegret d m n A hA hn ha _ _ η hη hleg hsub run) ?_
  apply add_le_add_right
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun t _ => ?_
  unfold expVal
  rw [sum_comm (s := univ (α := Fin d)), mul_sum, mul_sum]
  refine sum_le_sum fun tr _ => ?_
  have hx := (run.x_mem t tr).2
  have hv : ∀ i, grad (potF a ψ) (run.x t tr) i ∈ potDom a := by
    change grad (potF a ψ) (run.x t tr) ∈ {u : Fin d → ℝ | ∀ i, u i ∈ potDom a}
    rw [← hdom]
    exact ⟨_, hx, rfl⟩
  have hu := run.consistent t tr
  rw [hdom] at hu
  have hb := hbd _ _ hu hv (fun i => sub_le_self _ (mul_nonneg hη.le (hz t tr i)))
  rw [← mul_sum, mul_left_comm (1/η), mul_left_comm (η/2)]
  have ht : 0 ≤ trajProb run.p tr := prod_nonneg fun s _ => run.p_nonneg s tr _
  apply mul_le_mul_of_nonneg_left _ ht
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/η))
  rw [← mul_assoc, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [kaPGrad _ _ _ h _ hx]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kbRecip _ _ h _ (hx i)]
  field_simp
  ring

theorem kbSpecial :
  ∀ (d m n : ℕ) (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
    1 ≤ d → 1 ≤ m → m ≤ d → 1 ≤ n → IsCombinatorialSet m A →
    ∀ (q : ℝ), 1 < q →
      let η : ℝ := Real.sqrt ((2 / (q - 1)) *
        ((m : ℝ) ^ (1 - 2 / q) / (d : ℝ) ^ (1 - 2 / q)) * (1 / (n : ℝ)))
      ∀ (run : OSMDRun (n := n) A (posOrthant d) (potF (some 0) (infPotential q)) η),
        IsSemiBanditEstimate run →
        osmdRegret hA run.p run.z ≤
          q * Real.sqrt ((2 / (q - 1)) * (m : ℝ) * (d : ℝ) * (n : ℝ)) := by
  intro d m n A hA hd hm hmd hn ha q hq η run hz
  have hp : 0 < q := by linarith
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hη : 0 < η := by
    unfold η
    have : 0 < q-1 := by linarith
    positivity
  have hnn (t : Fin n) (tr : Fin n → A) (i : Fin d) : 0 ≤ run.zHat t tr i := by
    rw [hz t tr i]
    exact div_nonneg (mul_nonneg (run.z_adv.2 t tr i).1 (kbBinary ha (tr t).property i))
      ((run.x_mem t tr).2 i).le
  have hg := kbGeneral d m n A hA hd hm hmd hn ha _ _ (kbInf _ hq) η hη run hnn
  refine hg.trans (le_trans ?_ (kbOpt _ _ _ _ hm' hd' hn' hq))
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hη.le
    let x := run.x ⟨0,hn⟩ (fun _ => ⟨hA.choose,hA.choose_spec⟩)
    have hx : ∀ i, 0 ≤ x i := fun i => ((run.x_mem ⟨0,hn⟩ _).2 i).le
    have hm0 : ∑ i, x i = (m:ℝ) := kbSum run ha _ _
    have hpos : 0 < q/(q-1) := div_pos hp (by linarith)
    have hsup : A.sup' hA (potF (some 0) (infPotential q)) ≤ 0 := by
      refine sup'_le _ _ fun b hb => ?_
      rw [kbPotF _ hq _ (kbBinary ha hb)]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le)
        (sum_nonneg fun i _ => Real.rpow_nonneg (kbBinary ha hb i) _)
    have hi : 0 < 1/q := by positivity
    have hi' : 1/q < 1 := (div_lt_one hp).mpr hq
    have hj := kbJensen hd x hx _ hm' hm0 (1-1/q) (by linarith) (by linarith)
    rw [sub_sub_cancel] at hj
    rw [kbPotF _ hq x hx]
    linarith only [hsup, mul_le_mul_of_nonneg_left hj hpos.le]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (sum_le_sum fun t _ => kbMoment hA hd hm ha q hq run hz t)
    simp

-- [REPAIR] Theorem 4, L548-567. Positive m, d, n allow negative powers and the learning rate. Each run has positive means for the gradient and estimator. The claim gives a bound for such runs, not existence.
-- [NOTE] Theorem 4, L559. Nonnegative estimates preserve the entire dual domain since it is downward closed. The condition on the iterates is consistent with this.
-- [NOTE] L566. The estimates apply to each specified run. We first condition the second moment on the past, since x_t may depend on the history.
theorem prove_claim_6 : claim_6 := by
  refine ⟨kbGeneral,kbSpecial,?_⟩
  intro d m n A hA hd hm hmd hn ha
  have h := kbSpecial d m n A hA hd hm hmd hn ha 2 (by norm_num)
  have he : Real.sqrt ((2 / ((2:ℝ) - 1)) *
      ((m : ℝ) ^ (1 - 2 / (2:ℝ)) / (d : ℝ) ^ (1 - 2 / (2:ℝ))) * (1 / (n : ℝ))) =
      Real.sqrt (2 / (n:ℝ)) := by norm_num [div_eq_mul_inv]
  rw [he] at h
  simpa only [show 2 / ((2:ℝ) - 1) = 2 by norm_num] using h

end Sub.S11054
