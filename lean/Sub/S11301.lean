import Audit.A10905
import Audit.A10905s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11301

open Filter Asymptotics Audit.A10905
open scoped Topology
variable {d m : ℕ}

noncomputable def Q (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ) (v : OptVec d) : ℝ :=
  (1 / 2 : ℝ) * H v v

noncomputable def jetInner (d : ℕ) : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ := innerSL ℝ

noncomputable def bump (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ) (ε : ℝ) :
    OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ :=
  H + (2 * ε) • jetInner d

lemma lagr_jet (f : OptVec d → ℝ) (c : Fin m → OptVec d → ℝ) (x : OptVec d)
    (a : Fin m → ℝ)
    (h₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧
      ∀ i : Fin m, DifferentiableAt ℝ (c i) y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc₂ : ∀ i : Fin m, DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (h₀ : gradient (eqLagr f c a) x = 0) :
    let L := eqLagr f c a
    (∀ᶠ y in 𝓝 x, HasFDerivAt L (fderiv ℝ L y) y) ∧
      fderiv ℝ L x = 0 ∧ DifferentiableAt ℝ (fderiv ℝ L) x := by
  let D : OptVec d → (OptVec d →L[ℝ] ℝ) := fun y : OptVec d =>
    fderiv ℝ f y - ∑ i, a i • fderiv ℝ (c i) y
  have hD : ∀ᶠ y in 𝓝 x, HasFDerivAt (eqLagr f c a) (D y) y := by
    filter_upwards [h₁] with y hy
    have hsum : HasFDerivAt (fun z : OptVec d => ∑ i, a i * c i z)
        (∑ i, a i • fderiv ℝ (c i) y) y := by
      refine HasFDerivAt.fun_sum (A := fun (i : Fin m) (z : OptVec d) => a i * c i z) ?_
      intro i _
      exact (hy.2 i).hasFDerivAt.const_smul (a i)
    exact hy.1.hasFDerivAt.sub hsum
  have hsum₂ : DifferentiableAt ℝ
      (fun y : OptVec d => ∑ i, a i • fderiv ℝ (c i) y) x := by
    refine DifferentiableAt.fun_sum (A := fun i : Fin m => a i • fderiv ℝ (c i)) ?_
    intro i _
    exact (hc₂ i).const_smul (a i)
  refine ⟨?_, ?_, (h₂.sub hsum₂).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hD] with y hy
    exact hy.differentiableAt.hasFDerivAt
  · rw [← toDual_gradient, h₀, map_zero]
  · filter_upwards [hD] with y hy
    exact hy.fderiv

lemma Q_hasFDeriv (B : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ)
    (hs : ∀ u v : OptVec d, B u v = B v u) (z : OptVec d) :
    HasFDerivAt (Q B) (B z) z := by
  have hb := B.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z)
  refine (hb.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  change (1 / 2 : ℝ) * (B z v + B v z) = B z v
  rw [hs v z]
  ring

lemma peano (L : OptVec d → ℝ) (x : OptVec d) (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ)
    (h₁ : ∀ᶠ y in 𝓝 x, HasFDerivAt L (fderiv ℝ L y) y)
    (h₀ : fderiv ℝ L x = 0)
    (h₂ : HasFDerivAt (fderiv ℝ L) H x) :
    (fun y => L y - L x - Q H (y - x)) =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  have hs := second_derivative_symmetric_of_eventually h₁ h₂
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h₁
  let R : OptVec d → ℝ := fun y => L y - L x - Q H (y - x)
  let R' : OptVec d → OptVec d →L[ℝ] ℝ := fun y => fderiv ℝ L y - H (y - x)
  have hR : ∀ y ∈ Metric.ball x r, HasFDerivWithinAt R (R' y) (Metric.ball x r) y := by
    intro y hy
    have hQ : HasFDerivAt (fun z : OptVec d => Q H (z - x)) (H (y - x)) y :=
      (Q_hasFDeriv H hs (y - x)).comp y (f := fun z : OptVec d => z - x)
        (hasFDerivAt_sub_const x)
    exact (((hball y hy).sub_const (L x)).sub hQ).hasFDerivWithinAt
  have hn := nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)
  have hR' : R' =o[𝓝[Metric.ball x r] x] (fun y => ‖y - x‖ ^ 1) := by
    rw [hn]
    simpa only [h₀, sub_zero, pow_one] using h₂.isLittleO.norm_right
  have hrem := (convex_ball x r).isLittleO_pow_succ (n := 1) (Metric.mem_ball_self hr) hR hR'
  have hRx : R x = 0 := by simp [R, Q]
  simpa only [hn, hRx, sub_zero] using hrem

theorem tangent_iff (c : Fin m → OptVec d → ℝ) (x v : OptVec d) :
    v ∈ (eqNormal c x).orthogonal ↔ ∀ i : Fin m, fderiv ℝ (c i) x v = 0 := by
  rw [eqNormal, Submodule.mem_orthogonal]
  constructor
  · intro hv i
    rw [← inner_gradient_left]
    exact hv _ (Submodule.subset_span (Set.mem_range_self i))
  · intro hv y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [inner_gradient_left, hv i]
    | zero => exact inner_zero_left _
    | add y z _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    | smul a y _ h => rw [inner_smul_left, h, mul_zero]

theorem to_smooth : Audit.A10905.claim_4 → Audit.A10905s4.claim_1 := by
  intro h d m
  dsimp only
  intro f c w hreg hw hμ
  obtain ⟨U, hU, hwU, hf, hc⟩ := hreg
  obtain ⟨μ, h0, hpos⟩ := hμ
  change HasFDerivAt (eqLagr f c μ) 0 w at h0
  have hfirst (g : OptVec d → ℝ) (hg : ContDiffOn ℝ 2 g U)
      (z : OptVec d) (hz : z ∈ U) : DifferentiableAt ℝ g z :=
    (hg.differentiableOn two_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hsecond (g : OptVec d → ℝ) (hg : ContDiffOn ℝ 2 g U) :
      DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.fderiv_of_isOpen (m := 1) hU (le_of_eq one_add_one_eq_two)).differentiableOn_one.differentiableAt
      (hU.mem_nhds hwU)
  refine h d m f c w ?_ (hsecond f hf) ?_ hw μ ?_ ?_
  · obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hwU)
    refine ⟨r, hr, ?_⟩
    intro z hz
    have hzU : z ∈ U := hrU (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
    exact ⟨hfirst f hf z hzU, fun i : Fin m => hfirst (c i) (hc i) z hzU⟩
  · intro i
    exact ⟨hfirst (c i) (hc i) w hwU, hsecond (c i) (hc i)⟩
  · rw [gradient, h0.fderiv, map_zero]
  · intro v hv hne
    exact hpos v ((tangent_iff c w v).mp hv) hne

theorem quadDeriv (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ) (z : OptVec d) :
    HasFDerivAt (fun y : OptVec d => H y y) (H z + H.flip z) z := by
  simpa only [id_eq, ContinuousLinearMap.comp_id] using
    H.hasFDerivAt.clm_apply (hasFDerivAt_id z)

noncomputable def model (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ) (z : OptVec d) : ℝ :=
  H z z - ‖z‖ ^ 2 * ‖z‖ ^ 2

theorem model_jet (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ) :
    ContDiff ℝ 2 (model H) ∧ HasFDerivAt (model H) (0 : OptVec d →L[ℝ] ℝ) 0 ∧
      fderiv ℝ (fderiv ℝ (model H)) 0 = H + H.flip := by
  have hN : ContDiff ℝ 2 (fun z : OptVec d => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hQ : ContDiff ℝ 2 (fun z : OptVec d => H z z) :=
    H.contDiff.clm_apply contDiff_id
  refine ⟨hQ.sub (hN.mul hN), ?_⟩
  let G : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ := (2 : ℕ) • jetInner d
  let W : OptVec d → OptVec d →L[ℝ] ℝ := fun z : OptVec d => ‖z‖ ^ 2 • G z
  have hG (z : OptVec d) : HasFDerivAt (fun y : OptVec d => ‖y‖ ^ 2) (G z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hD (z : OptVec d) :
      HasFDerivAt (model H) (H z + H.flip z - (W z + W z)) z :=
    (quadDeriv H z).sub ((hG z).mul (hG z))
  constructor
  · simpa [W] using hD 0
  · have hW : HasFDerivAt W (0 : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ) 0 := by
      simpa [W] using (hG 0).fun_smul G.hasFDerivAt
    have hD' : fderiv ℝ (model H) =
        (fun z : OptVec d => H z + H.flip z - (W z + W z)) :=
      funext fun z : OptVec d => (hD z).fderiv
    rw [hD']
    simpa only [add_zero, sub_zero] using
      ((H.hasFDerivAt.fun_add H.flip.hasFDerivAt).fun_sub (hW.fun_add hW)).fderiv

theorem smooth_bound (hs : Audit.A10905s4.claim_1)
    (A : Fin m → OptVec d →L[ℝ] ℝ) (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ)
    (hp : ∀ v : OptVec d, (∀ i : Fin m, A i v = 0) → v ≠ 0 → 0 < H v v) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : OptVec d, (∀ i : Fin m, A i v = 0) → κ * ‖v‖ ^ 2 ≤ H v v := by
  obtain ⟨hC, h0, h2⟩ := model_jet H
  have hmin : ∃ r : ℝ, 0 < r ∧ ∀ z : OptVec d, (∀ i : Fin m, A i z = 0) →
      z ≠ 0 → ‖z - 0‖ < r → model H 0 < model H z := by
    apply hs d m (model H) (fun i : Fin m => ⇑(A i)) 0
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, hC.contDiffOn,
        fun i : Fin m => (A i).contDiff.contDiffOn⟩
    · exact fun i : Fin m => map_zero (A i)
    · refine ⟨0, ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
        ContinuousLinearMap.fderiv]
      refine ⟨h0, ?_⟩
      intro v hv hne
      rw [h2, add_apply, add_apply, ContinuousLinearMap.flip_apply]
      exact add_pos (hp v hv hne) (hp v hv hne)
  obtain ⟨r, hr, hstrict⟩ := hmin
  let b : ℝ := r / 2
  have hb : 0 < b := half_pos hr
  refine ⟨b ^ 2, sq_pos_of_pos hb, ?_⟩
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := b / ‖v‖
  have ht : 0 < t := div_pos hb hvp
  have htb : t * ‖v‖ = b := div_mul_cancel₀ b hvp.ne'
  have hz : ‖t • v‖ = b := by rw [norm_smul, Real.norm_of_nonneg ht.le, htb]
  have hfeas (i : Fin m) : A i (t • v) = 0 := by rw [map_smul, hv i, smul_zero]
  have hne : t • v ≠ 0 := norm_pos_iff.mp (hb.trans_eq hz.symm)
  have hlt : ‖t • v - 0‖ < r := by
    rw [sub_zero, hz]
    exact half_lt_self hr
  have hquad : b ^ 2 * b ^ 2 < H (t • v) (t • v) := by
    simpa [model, hz, sub_pos] using hstrict (t • v) hfeas hne hlt
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  calc
    t ^ 2 * (b ^ 2 * ‖v‖ ^ 2) = b ^ 2 * (t * ‖v‖) ^ 2 := by ring
    _ = b ^ 2 * b ^ 2 := by rw [htb]
    _ ≤ H (t • v) (t • v) := hquad.le
    _ = t ^ 2 * H v v := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring

theorem split_linear (A : OptVec d →L[ℝ] (Fin m → ℝ)) :
    ∃ B : (Fin m → ℝ) →L[ℝ] OptVec d, ∀ v : OptVec d, A (B (A v)) = A v := by
  let F : OptVec d →ₗ[ℝ] (Fin m → ℝ) := A.toLinearMap
  obtain ⟨g, hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨b, hb⟩ := g.exists_extend
  refine ⟨LinearMap.toContinuousLinearMap b, ?_⟩
  intro v
  have hbv : b (F v) = g (F.rangeRestrict v) :=
    LinearMap.congr_fun hb (F.rangeRestrict v)
  change F (b (F v)) = F v
  rw [hbv]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (F.rangeRestrict v))

theorem tangent_correction {c : Fin m → OptVec d → ℝ} {x : OptVec d}
    (hc : ∀ i : Fin m, DifferentiableAt ℝ (c i) x) (hx : eqFeas c x) :
    ∃ e : OptVec d → OptVec d, (e =o[𝓝 x] (fun y : OptVec d => y - x)) ∧
      ∀ y : OptVec d, eqFeas c y → ∀ i : Fin m, fderiv ℝ (c i) x (y - x + e y) = 0 := by
  let C : OptVec d → Fin m → ℝ := fun (y : OptVec d) (i : Fin m) => c i y
  let A : OptVec d →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi (fun i : Fin m => fderiv ℝ (c i) x)
  have hC : HasFDerivAt C A x :=
    (hasFDerivAt_pi (φ := c) (φ' := fun i : Fin m => fderiv ℝ (c i) x)).mpr
      (fun i : Fin m => (hc i).hasFDerivAt)
  obtain ⟨B, hB⟩ := split_linear A
  let e : OptVec d → OptVec d := fun y : OptVec d => B (C y - C x - A (y - x))
  refine ⟨e, (B.isBigO_comp _ _).trans_isLittleO hC.isLittleO, ?_⟩
  intro y hy i
  have hCy : C y = 0 := funext (fun j : Fin m => hy j)
  have hCx : C x = 0 := funext (fun j : Fin m => hx j)
  have hAy : A (y - x + e y) = 0 := by
    simp only [e, hCy, hCx, sub_zero, zero_sub, map_neg, map_add, hB, add_neg_cancel]
  exact congrFun hAy i

lemma quad_shift (J : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ)
    {x : OptVec d} {u e : OptVec d → OptVec d} (he : e =o[𝓝 x] u) :
    (fun y => Q J (u y + e y) - Q J (u y)) =o[𝓝 x] (fun y => ‖u y‖ ^ 2) := by
  have hu : u =O[𝓝 x] u := isBigO_refl u _
  have ht : (fun y => u y + e y) =O[𝓝 x] u := hu.add_isLittleO he
  have heu : (fun y => J (e y) (u y)) =o[𝓝 x] (fun y => ‖u y‖ * ‖u y‖) :=
    (J.isBoundedBilinearMap.isBigO_comp (g := e) (h := u)).trans_isLittleO
      (he.norm_norm.mul_isBigO hu.norm_norm)
  have hte : (fun y => J (u y + e y) (e y)) =o[𝓝 x] (fun y => ‖u y‖ * ‖u y‖) :=
    (J.isBoundedBilinearMap.isBigO_comp (g := fun y => u y + e y) (h := e)).trans_isLittleO
      (ht.norm_norm.mul_isLittleO he.norm_norm)
  simp only [pow_two]
  refine ((heu.add hte).const_mul_left (1 / 2 : ℝ)).congr_left ?_
  intro y
  simp only [Q, map_add, add_apply]
  ring

theorem from_smooth : Audit.A10905s4.claim_1 → Audit.A10905.claim_4 := by
  intro hS d m f c x hdiff hf hc hx a hstat hpos
  let L := eqLagr f c a
  let H := fderiv ℝ (fderiv ℝ L) x
  let A : Fin m → OptVec d →L[ℝ] ℝ := fun i => fderiv ℝ (c i) x
  obtain ⟨r, hr, hrb⟩ := hdiff
  have hn : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ ∀ i : Fin m, DifferentiableAt ℝ (c i) z := by
    refine Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, ?_⟩
    intro z hz
    exact hrb z (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
  obtain ⟨h₁, h₀, h₂⟩ := lagr_jet f c x a hn hf (fun i => (hc i).2) hstat
  have hp := peano L x H h₁ h₀ h₂.hasFDerivAt
  obtain ⟨κ, hk, hbound⟩ := smooth_bound hS A H
    (fun v hv hne => hpos v ((tangent_iff c x v).mpr hv) hne)
  obtain ⟨e, he, hc'⟩ := tangent_correction (fun i => (hc i).1) hx
  let J := H - κ • jetInner d
  have hj (u : OptVec d) : Q J u = Q H u - (κ / 2) * ‖u‖ ^ 2 := by
    have hu : jetInner d u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    simp only [J, Q, sub_apply, smul_apply, smul_eq_mul, hu]
    ring
  have hjpos (y : OptVec d) (hy : eqFeas c y) : 0 ≤ Q J (y - x + e y) := by
    rw [hj, Q]
    linarith only [hbound (y - x + e y) (hc' y hy)]
  have hR : (fun z => L z - L x - Q J (z - x + e z) - (κ / 2) * ‖z - x‖ ^ 2)
      =o[𝓝 x] (fun z => ‖z - x‖ ^ 2) := by
    refine (hp.sub (quad_shift J he)).congr_left ?_
    intro z
    rw [hj (z - x)]
    ring
  have hL (z : OptVec d) (hz : eqFeas c z) : L z = f z := by
    change ∀ i, c i z = 0 at hz
    simp [L, eqLagr, hz]
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hR.def (show 0 < κ / 4 by positivity))
  refine ⟨ρ, hρ, ?_⟩
  intro y hy hne hyr
  have h := hb y (by rwa [Metric.mem_ball, dist_eq_norm])
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), hL _ hy, hL x hx] at h
  have hn0 := mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith only [(abs_le.mp h).1, hjpos y hy, hn0]

theorem solution : Audit.A10905.claim_4 ↔ Audit.A10905s4.claim_1 :=
  ⟨to_smooth, from_smooth⟩

end Sub.S11301
