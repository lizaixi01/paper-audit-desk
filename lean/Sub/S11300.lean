import Audit.A10905
import Audit.A10905s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11300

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

lemma range_pi_top (A : Fin m → (OptVec d →L[ℝ] ℝ)) (hi : LinearIndependent ℝ A) :
    (ContinuousLinearMap.pi A).range = ⊤ := by
  by_contra h
  obtain ⟨Λ, hne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have hΛ : ∀ y : OptVec d, Λ (ContinuousLinearMap.pi A y) = 0 :=
    fun y => LinearMap.mem_ker.mp (hker ⟨y, rfl⟩)
  obtain ⟨b, rfl⟩ := (LinearEquiv.piRing ℝ ℝ (Fin m) ℝ).symm.surjective Λ
  have hsum : ∑ i, b i • A i = 0 := by
    ext y
    simpa [mul_comm] using hΛ y
  have hb : b = 0 := funext (Fintype.linearIndependent_iff.mp hi b hsum)
  exact hne (by rw [hb, map_zero])

lemma feasible_chart (c : Fin m → OptVec d → ℝ) (x : OptVec d)
    (A : Fin m → (OptVec d →L[ℝ] ℝ)) (hf : ∀ i : Fin m, c i x = 0)
    (hi : LinearIndependent ℝ A) (hs : ∀ i : Fin m, HasStrictFDerivAt (c i) (A i) x) :
    let K := (ContinuousLinearMap.pi A).ker
    ∃ γ : K → OptVec d, γ 0 = x ∧ HasFDerivAt γ K.subtypeL 0 ∧
      ∀ᶠ z in 𝓝 (0 : K), ∀ i : Fin m, c i (γ z) = 0 := by
  let C : OptVec d → Fin m → ℝ := fun y i => c i y
  let T := ContinuousLinearMap.pi A
  have hC : HasStrictFDerivAt C T x := hasStrictFDerivAt_pi.mpr hs
  have ht : T.range = ⊤ := range_pi_top A hi
  refine ⟨hC.implicitFunction C T ht (C x), hC.implicitFunction_apply_image ht,
    (hC.to_implicitFunction ht).hasFDerivAt, ?_⟩
  have hp : Tendsto (fun z : T.ker => (C x, z)) (𝓝 0) (𝓝 (C x, (0 : T.ker))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine (hp.eventually (hC.map_implicitFunction_eq ht)).mono ?_
  intro z hz i
  exact (congrFun hz i).trans (hf i)

lemma chart_peano (K : Submodule ℝ (OptVec d)) (L : OptVec d → ℝ) (x : OptVec d)
    (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ)
    (γ : K → OptVec d) (hγ₀ : γ 0 = x) (hγ : HasFDerivAt γ K.subtypeL 0)
    (hp : (fun y => L y - L x - Q H (y - x)) =o[𝓝 x] (fun y => ‖y - x‖ ^ 2)) :
    (fun z : K => L (γ z) - L x - Q H (z : OptVec d)) =o[𝓝 0] (fun z => ‖z‖ ^ 2) := by
  let u : K → OptVec d := fun z => γ z - x
  let j : K → OptVec d := fun z => (z : OptVec d)
  let e : K → OptVec d := fun z => u z - j z
  have he : e =o[𝓝 0] (fun z : K => z) := by
    simpa only [hγ₀, sub_zero, Submodule.subtypeL_apply] using hγ.isLittleO
  have hu : u =O[𝓝 0] (fun z : K => z) := by
    simpa only [hγ₀, sub_zero] using hγ.isBigO_sub
  have hj : j =O[𝓝 0] (fun z : K => z) := K.subtypeL.isBigO_id _
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [hγ₀] using hγ.continuousAt.tendsto
  have hR : (fun z : K => L (γ z) - L x - Q H (u z)) =o[𝓝 0] (fun z => ‖z‖ ^ 2) :=
    (hp.comp_tendsto ht).trans_isBigO (hu.norm_norm.pow 2)
  have heu : (fun z : K => H (e z) (u z)) =o[𝓝 0] (fun z => ‖z‖ * ‖z‖) :=
    (H.isBoundedBilinearMap.isBigO_comp (g := e) (h := u)).trans_isLittleO
      (he.norm_norm.mul_isBigO hu.norm_norm)
  have hje : (fun z : K => H (j z) (e z)) =o[𝓝 0] (fun z => ‖z‖ * ‖z‖) :=
    (H.isBoundedBilinearMap.isBigO_comp (g := j) (h := e)).trans_isLittleO
      (hj.norm_norm.mul_isLittleO he.norm_norm)
  have hQ : (fun z : K => Q H (u z) - Q H (j z)) =o[𝓝 0] (fun z => ‖z‖ ^ 2) := by
    simp only [pow_two]
    refine ((heu.add hje).const_mul_left (1 / 2 : ℝ)).congr_left ?_
    intro z
    simp only [Q, e, map_sub, sub_apply]
    ring
  refine (hR.add hQ).congr_left ?_
  intro z
  dsimp only [j]
  ring

lemma model_min (K : Submodule ℝ (OptVec d)) (H : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ)
    (g : K → ℝ) (hmin : ∀ᶠ z in 𝓝 (0 : K), 0 ≤ g z)
    (hp : (fun z : K => g z - Q H (z : OptVec d)) =o[𝓝 0] (fun z => ‖z‖ ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : OptVec d, z ∈ K → ‖z‖ < r → 0 ≤ Q (bump H ε) z := by
  have hlocal : ∀ᶠ (z : K) in 𝓝 0, 0 ≤ Q (bump H ε) (z : OptVec d) := by
    filter_upwards [hmin, hp.def hε] with z hz herr
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at herr
    have hinner : jetInner d z z = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq (z : OptVec d)
    calc
      0 ≤ g z := hz
      _ ≤ Q H z + ε * ‖z‖ ^ 2 := sub_le_iff_le_add'.mp ((le_abs_self _).trans herr)
      _ = Q (bump H ε) z := by
        simp only [Q, bump, add_apply, smul_apply, smul_eq_mul, hinner]
        ring
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.mp hlocal
  refine ⟨r, hr, ?_⟩
  intro z hz hzr
  apply hrb ⟨z, hz⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact hzr

lemma smooth_model (hS : Audit.A10905s3.claim_1)
    (A : Fin m → (OptVec d →L[ℝ] ℝ)) (hi : LinearIndependent ℝ A) (a : Fin m → ℝ)
    (B : OptVec d →L[ℝ] OptVec d →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hmin : ∃ r : ℝ, 0 < r ∧ ∀ z : OptVec d, z ∈ (ContinuousLinearMap.pi A).ker →
      ‖z‖ < r → 0 ≤ Q B z) :
    ∀ v : OptVec d, (∀ i, A i v = 0) → 0 ≤ B v v := by
  let c : Fin m → OptVec d → ℝ := fun i z => A i z
  let F : OptVec d → ℝ := fun z => Q B z + ∑ i, a i * A i z
  have hL : (fun z => F z - ∑ i, a i * c i z) = Q B := by
    funext z
    exact add_sub_cancel_right _ _
  have D : fderiv ℝ (Q B) = ⇑B := funext fun z => (Q_hasFDeriv B hs z).fderiv
  have Dc : ∀ i, fderiv ℝ (c i) 0 = A i := fun i => (A i).fderiv
  have hreg : ContDiff ℝ 2 F := by
    unfold F Q
    fun_prop
  have hF : F 0 = 0 := by simp [F, Q]
  have hminF : ∃ r : ℝ, 0 < r ∧ ∀ z : OptVec d, (∀ i, c i z = 0) →
      ‖z - 0‖ < r → F 0 ≤ F z := by
    obtain ⟨r, hr, hb⟩ := hmin
    refine ⟨r, hr, ?_⟩
    intro z hz hzr
    change ∀ i, A i z = 0 at hz
    have hzK : z ∈ (ContinuousLinearMap.pi A).ker := by
      change (ContinuousLinearMap.pi A) z = 0
      exact funext hz
    rw [sub_zero] at hzr
    simpa [hF, show F z = Q B z by simp [F, hz]] using hb z hzK hzr
  have hli : LinearIndependent ℝ (fun i => fderiv ℝ (c i) 0) := by
    simpa only [Dc] using hi
  have hzero : HasFDerivAt (fun z => F z - ∑ i, a i * c i z)
      (0 : OptVec d →L[ℝ] ℝ) 0 := by
    rw [hL]
    simpa only [map_zero] using Q_hasFDeriv B hs 0
  intro v hv
  have htan : ∀ i, fderiv ℝ (c i) 0 v = 0 := by
    intro i
    rw [Dc, hv]
  have h := hS d m F c 0
    ⟨Set.univ, isOpen_univ, Set.mem_univ _, hreg.contDiffOn,
      fun i => (A i).contDiff.contDiffOn⟩
    (fun i => map_zero (A i)) hminF hli a hzero v htan
  change 0 ≤ fderiv ℝ (fderiv ℝ (fun z => F z - ∑ i, a i * c i z)) 0 v v at h
  rwa [hL, D, B.fderiv] at h

theorem forward3 : Audit.A10905.claim_3 → Audit.A10905s3.claim_1 := by
  intro hP d m E f c w hreg feasible tangent hw hmin hli a L hstat v hv
  obtain ⟨U, hU, hwU, hf, hc⟩ := hreg
  have hlocal : eqMin f c w := ⟨hw, hmin⟩
  have hgrad : LinearIndependent ℝ (fun i : Fin m => gradient (c i) w) := by
    let e := (InnerProductSpace.toDual ℝ (OptVec d)).toLinearEquiv
    exact hli.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  have hzero : gradient (eqLagr f c a) w = 0 := by
    change gradient L w = 0
    rw [gradient, hstat.fderiv, map_zero]
  refine hP d m c f w hlocal hgrad ?_ ?_ ?_ a hzero v hv
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hwU)
    refine ⟨r, hr, ?_⟩
    intro y hy
    have hyU : U ∈ 𝓝 y := hU.mem_nhds (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
    exact ⟨(hf.contDiffAt hyU).differentiableAt (by simp),
      fun i : Fin m => ((hc i).contDiffAt hyU).differentiableAt (by simp)⟩
  · exact ((hf.contDiffAt (hU.mem_nhds hwU)).fderiv_right (m := 1)
      (by rw [one_add_one_eq_two])).differentiableAt_one
  · intro i
    exact (((hc i).contDiffAt (hU.mem_nhds hwU)).fderiv_right (m := 1)
      (by rw [one_add_one_eq_two])).differentiableAt_one

theorem backward3 : Audit.A10905s3.claim_1 → Audit.A10905.claim_3 := by
  intro hS d m c f x hmin hgrad hdiff hf hc a hstat v hv
  let A : Fin m → OptVec d →L[ℝ] ℝ := fun i => fderiv ℝ (c i) x
  let K := (ContinuousLinearMap.pi A).ker
  let L := eqLagr f c a
  let H := fderiv ℝ (fderiv ℝ L) x
  have hi : LinearIndependent ℝ A := by
    let e := (InnerProductSpace.toDual ℝ (OptVec d)).toLinearEquiv
    have hi' := hgrad.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    have hA : e.toLinearMap ∘ (fun i : Fin m => gradient (c i) x) = A := by
      funext i
      exact toDual_gradient
    rwa [hA] at hi'
  obtain ⟨r, hr, hrb⟩ := hdiff
  have hn : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ ∀ i : Fin m, DifferentiableAt ℝ (c i) z := by
    refine Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, ?_⟩
    intro z hz
    exact hrb z (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
  have hstrict : ∀ i : Fin m, HasStrictFDerivAt (c i) (A i) x := by
    intro i
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (hn.mono fun _ hz => (hz.2 i).hasFDerivAt) (hc i).continuousAt
  obtain ⟨hx, r', hr', hm⟩ := hmin
  obtain ⟨γ, hγ₀, hγ, hfeas⟩ := feasible_chart c x A hx hi hstrict
  obtain ⟨h₁, h₀, h₂⟩ := lagr_jet f c x a hn hf hc hstat
  have hp := chart_peano K L x H γ hγ₀ hγ (peano L x H h₁ h₀ h₂.hasFDerivAt)
  have hL (z : OptVec d) (hz : eqFeas c z) : L z = f z := by
    change ∀ i, c i z = 0 at hz
    simp [L, eqLagr, hz]
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [hγ₀] using hγ.continuousAt.tendsto
  have hmL : ∀ᶠ z in 𝓝 (0 : K), 0 ≤ L (γ z) - L x := by
    filter_upwards [hfeas, ht.eventually (Metric.ball_mem_nhds x hr')] with z hz hzr
    rw [hL _ hz, hL x hx]
    exact sub_nonneg.mpr (hm _ hz (by rwa [dist_eq_norm] at hzr))
  have hs : ∀ u w : OptVec d, H u w = H w u :=
    second_derivative_symmetric_of_eventually h₁ h₂.hasFDerivAt
  have he (ε : ℝ) (hε : 0 < ε) : 0 ≤ H v v + (2 * ε) * ‖v‖ ^ 2 := by
    have hs' : ∀ u w : OptVec d, bump H ε u w = bump H ε w u := by
      intro u w
      have hiw : jetInner d u w = jetInner d w u := real_inner_comm w u
      simp only [bump, add_apply, smul_apply,
        hs u w, hiw]
    have hb := smooth_model hS A hi a (bump H ε) hs'
      (model_min K H (fun z : K => L (γ z) - L x) hmL hp ε hε) v hv
    have hiv : jetInner d v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    simpa only [bump, add_apply, smul_apply,
      smul_eq_mul, hiv] using hb
  have hcont : Continuous (fun ε : ℝ => H v v + (2 * ε) * ‖v‖ ^ 2) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => H v v + (2 * ε) * ‖v‖ ^ 2) (𝓝[>] 0) (𝓝 (H v v)) := by
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => he ε hε)

theorem solution : Audit.A10905.claim_3 ↔ Audit.A10905s3.claim_1 :=
  ⟨forward3, backward3⟩

end Sub.S11300
