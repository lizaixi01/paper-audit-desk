import Mathlib
import Audit.A4252

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9086

open scoped BigOperators

private lemma mot_isometry (g : Audit.A4252.Mot) (z w : ℂ) :
    dist (g.1 z) (g.1 w) = dist z w := by
  rcases g.2 with ⟨a, b, ha, hfg⟩
  rw [hfg z, hfg w, Complex.dist_eq, Complex.dist_eq]
  have hsub : a * z + b - (a * w + b) = a * (z - w) := by ring
  rw [hsub, norm_mul, ha, one_mul]

private lemma mot_injective (g : Audit.A4252.Mot) : Function.Injective g.1 := by
  intro z w h
  have hd : dist z w = 0 := by
    rw [← mot_isometry g z w, h, dist_self]
  exact dist_eq_zero.mp hd

private lemma overlapCard_eq_preimageCard (P : Finset ℂ) (g : Audit.A4252.Mot) :
    Audit.A4252.overlapCard P g = (P.filter fun p => g.1 p ∈ P).card := by
  classical
  unfold Audit.A4252.overlapCard Audit.A4252.motionImage
  have heq : P ∩ P.image g.1 = (P.filter fun p => g.1 p ∈ P).image g.1 := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hqP, p, hpP, rfl⟩
      exact ⟨p, ⟨hpP, hqP⟩, rfl⟩
    · rintro ⟨p, ⟨hpP, hgpP⟩, rfl⟩
      exact ⟨hgpP, p, hpP, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (mot_injective g)]

theorem prove_claim_7 : Audit.A4252.claim_7 := by
  classical
  intro P g k hk
  set T : Finset ℂ := P.filter fun p => g.1 p ∈ P
  have hT : T.card = k := by
    rw [← overlapCard_eq_preimageCard P g]
    exact hk
  let φ : ℂ × ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun pq => (pq, (g.1 pq.1, g.1 pq.2))
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    exact congrArg Prod.fst huv
  have himg : T.offDiag.image φ = Audit.A4252.elekesFiber P g := by
    ext q
    simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_filter, T,
      Audit.A4252.elekesFiber, Audit.A4252.cQset, Finset.product_eq_sprod, Finset.mem_product]
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨⟨hp1P, hgp1P⟩, ⟨hp2P, hgp2P⟩, hne⟩, rfl⟩
      refine ⟨⟨⟨⟨hp1P, hp2P⟩, ⟨hgp1P, hgp2P⟩⟩, ?_, ?_⟩, rfl, rfl⟩
      · exact (mot_isometry g p1 p2).symm
      · exact dist_ne_zero.mpr hne
    · rintro ⟨⟨⟨⟨hp1P, hp2P⟩, ⟨hq1P, hq2P⟩⟩, _, hdne⟩, h1, h2⟩
      refine ⟨(q.1.1, q.1.2), ⟨⟨hp1P, ?_⟩, ⟨hp2P, ?_⟩, dist_ne_zero.mp hdne⟩, ?_⟩
      · rwa [h1]
      · rwa [h2]
      · rcases q with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
        simp only [φ] at h1 h2 ⊢
        rw [h1, h2]
  rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.offDiag_card, hT]
  rw [Nat.choose_two_right]
  have heven : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩
      have : 2 * m + 1 - 1 = 2 * m := by omega
      rw [this]
      ring
  rw [Nat.mul_div_cancel' heven]
  cases k with
  | zero => simp
  | succ m =>
    have : m + 1 - 1 = m := by omega
    rw [this]
    have hmul : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      calc (m + 1) * (m + 1) - (m + 1)
          = (m + 1) * m + (m + 1) - (m + 1) := by ring_nf
        _ = (m + 1) * m := Nat.add_sub_cancel _ _
    exact hmul

theorem prove_claim_9 : Audit.A4252.claim_9 := by
  classical
  intro P g k
  suffices h : Audit.A4252.overlapCard P g = Audit.A4252.curveIncidence P g by
    rw [h]
  rw [overlapCard_eq_preimageCard P g]
  unfold Audit.A4252.curveIncidence
  let ψ : ℂ → ℂ × ℂ := fun p => (p, g.1 p)
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    exact congrArg Prod.fst huv
  have himg : (P.filter fun p => g.1 p ∈ P).image ψ =
      (P.product P).filter fun pq => g.1 pq.1 = pq.2 := by
    ext pq
    simp only [Finset.mem_image, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    constructor
    · rintro ⟨p, ⟨hpP, hgpP⟩, rfl⟩
      exact ⟨⟨hpP, hgpP⟩, rfl⟩
    · rintro ⟨⟨hpP, hqP⟩, heq⟩
      refine ⟨pq.1, ⟨hpP, ?_⟩, ?_⟩
      · rwa [heq]
      · rcases pq with ⟨p, q⟩
        simp only [ψ] at heq ⊢
        rw [heq]
  rw [← himg, Finset.card_image_of_injective _ hψ_inj]

private lemma sin_half_arg_ne_zero {a : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    Real.sin (Complex.arg a / 2) ≠ 0 := by
  have h1 : -Real.pi < Complex.arg a := Complex.neg_pi_lt_arg a
  have h2 : Complex.arg a ≤ Real.pi := Complex.arg_le_pi a
  intro hsin
  have harg0 : Complex.arg a = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneg : Real.sin (Complex.arg a / 2) < 0 := by
        have hpos : 0 < Real.sin (-(Complex.arg a / 2)) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos
        linarith
      linarith
    · have hpos : 0 < Real.sin (Complex.arg a / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
  have hre : a.re = 1 := by
    have := Complex.cos_arg (show a ≠ 0 by intro h0; rw [h0, norm_zero] at ha; norm_num at ha)
    rw [ha, div_one, harg0, Real.cos_zero] at this
    exact this.symm
  have him : a.im = 0 := by
    have := Complex.sin_arg a
    rw [ha, div_one, harg0, Real.sin_zero] at this
    exact this.symm
  apply ha1
  apply Complex.ext
  · exact hre
  · exact him

private lemma rhoParam_eq_line {p q a b : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1) (heq : a * p + b = q) :
    Audit.A4252.rhoParam a b =
      ![(p.re + q.re) / 2, (p.im + q.im) / 2, 0] +
        (Real.cos (Complex.arg a / 2) / Real.sin (Complex.arg a / 2)) •
          ![(p.im - q.im) / 2, (q.re - p.re) / 2, 1] := by
  set θ := Complex.arg a
  set t := Real.cos (θ / 2) / Real.sin (θ / 2)
  have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha; norm_num at ha
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := sin_half_arg_ne_zero ha ha1
  have hare : a.re = Real.cos θ := by
    have := Complex.cos_arg ha0
    rw [ha, div_one] at this
    exact this.symm
  have haim : a.im = Real.sin θ := by
    have := Complex.sin_arg a
    rw [ha, div_one] at this
    exact this.symm
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this
    exact this
  have hpyth : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  set c0 : ℂ := ⟨(p.re + q.re) / 2 + t * ((p.im - q.im) / 2),
                  (p.im + q.im) / 2 + t * ((q.re - p.re) / 2)⟩
  have h1c : 1 - (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) = 2 * Real.sin (θ / 2) ^ 2 := by
    linarith [hpyth]
  have hmul : (1 - a) * c0 = b := by
    have hb : b = q - a * p := by linear_combination heq
    rw [hb]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        hare, haim, hcos, hsin, c0, t]
      field_simp [hsin_ne]
      rw [h1c]
      linear_combination 2 * Real.sin (θ / 2) * q.re * hpyth
    · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        hare, haim, hcos, hsin, c0, t]
      field_simp [hsin_ne]
      rw [h1c]
      linear_combination 2 * Real.sin (θ / 2) * q.im * hpyth
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have hc : b / (1 - a) = c0 := by
    rw [div_eq_iff h1a, mul_comm, hmul]
  ext i
  fin_cases i
  · simp [Audit.A4252.rhoParam, hc, c0, t, θ]
  · simp [Audit.A4252.rhoParam, hc, c0, t, θ]
  · simp [Audit.A4252.rhoParam, t, θ]

theorem prove_claim_10 : Audit.A4252.claim_10 := by
  intro p q
  set x₀ : Audit.A4252.Vec 3 := ![(p.re + q.re) / 2, (p.im + q.im) / 2, 0]
  set v : Audit.A4252.Vec 3 := ![(p.im - q.im) / 2, (q.re - p.re) / 2, 1]
  have hv : v ≠ 0 := by
    intro h0
    have h2 : v 2 = 0 := congrFun h0 2
    norm_num [v] at h2
  let L : AffineSubspace ℝ (Audit.A4252.Vec 3) := AffineSubspace.mk' x₀ (Submodule.span ℝ {v})
  have hdir : Module.finrank ℝ L.direction = 1 := by
    change Module.finrank ℝ (AffineSubspace.mk' x₀ (Submodule.span ℝ {v})).direction = 1
    rw [AffineSubspace.direction_mk', finrank_span_singleton hv]
  refine ⟨⟨L, hdir⟩, ?_⟩
  ext r
  simp only [Set.mem_ofPred_eq, Audit.A4252.Srho]
  have hmemL : r ∈ L ↔ ∃ t : ℝ, r = x₀ + t • v := by
    change r ∈ AffineSubspace.mk' x₀ (Submodule.span ℝ {v}) ↔ _
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hvsub : r - x₀ = t • v := by
        simpa [vsub_eq_sub] using ht.symm
      rw [← hvsub]
      abel
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      simp [vsub_eq_sub]
  rw [hmemL]
  constructor
  · rintro ⟨a, b, ha, ha1, heq, rfl⟩
    exact ⟨Real.cos (Complex.arg a / 2) / Real.sin (Complex.arg a / 2),
      rhoParam_eq_line ha ha1 heq⟩
  · rintro ⟨t, rfl⟩
    have hpos : 0 < t ^ 2 + 1 := by positivity
    have hne0 : t ^ 2 + 1 ≠ 0 := ne_of_gt hpos
    let a : ℂ := ⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩
    let b : ℂ := q - a * p
    have ha_norm : ‖a‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hsq : a.re * a.re + a.im * a.im = 1 := by
        simp only [a]
        field_simp [hne0]
        ring
      rw [hsq, Real.sqrt_one]
    have ha_ne1 : a ≠ 1 := by
      intro h1
      have hre : a.re = 1 := congrArg Complex.re h1
      simp only [a] at hre
      have : t ^ 2 - 1 = t ^ 2 + 1 := (div_eq_iff hne0).mp hre |>.trans (one_mul _)
      linarith
    have heq : a * p + b = q := by simp [b]
    have hcot : Real.cos (Complex.arg a / 2) / Real.sin (Complex.arg a / 2) = t := by
      have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha_norm; norm_num at ha_norm
      have hare : Real.cos (Complex.arg a) = (t ^ 2 - 1) / (t ^ 2 + 1) := by
        have := Complex.cos_arg ha0
        rw [ha_norm, div_one] at this
        exact this
      have haim : Real.sin (Complex.arg a) = 2 * t / (t ^ 2 + 1) := by
        have := Complex.sin_arg a
        rw [ha_norm, div_one] at this
        exact this
      have hsin_ne : Real.sin (Complex.arg a / 2) ≠ 0 := sin_half_arg_ne_zero ha_norm ha_ne1
      by_cases ht : t = 0
      · subst ht
        have ha_neg1 : a = -1 := by
          apply Complex.ext <;> simp [a]
        rw [ha_neg1, Complex.arg_neg_one, Real.cos_pi_div_two, zero_div]
      · have hcos2 : 1 + Real.cos (Complex.arg a) = 2 * Real.cos (Complex.arg a / 2) ^ 2 := by
          have := Real.cos_two_mul (Complex.arg a / 2)
          have h2 : 2 * (Complex.arg a / 2) = Complex.arg a := by ring
          rw [h2] at this
          linarith
        have hsin2 : Real.sin (Complex.arg a) =
            2 * Real.sin (Complex.arg a / 2) * Real.cos (Complex.arg a / 2) := by
          have := Real.sin_two_mul (Complex.arg a / 2)
          have h2 : 2 * (Complex.arg a / 2) = Complex.arg a := by ring
          rw [h2] at this
          exact this
        have hcos_ne : Real.cos (Complex.arg a / 2) ≠ 0 := by
          intro hc0
          rw [hc0] at hcos2
          have : 1 + (t ^ 2 - 1) / (t ^ 2 + 1) = 0 := by linarith
          field_simp [hne0] at this
          have : 2 * t ^ 2 = 0 := by linarith
          exact ht (sq_eq_zero_iff.mp (by linarith))
        have hratio : Real.cos (Complex.arg a / 2) / Real.sin (Complex.arg a / 2) =
            (1 + Real.cos (Complex.arg a)) / Real.sin (Complex.arg a) := by
          rw [hcos2, hsin2]
          field_simp [hsin_ne, hcos_ne]
        rw [hratio, hare, haim]
        field_simp [hne0, ht]
        ring
    refine ⟨a, b, ha_norm, ha_ne1, heq, ?_⟩
    rw [rhoParam_eq_line ha_norm ha_ne1 heq, hcot]

private lemma hasDerivAt_eval_line (p : Audit.A4252.Poly3) (x v : Audit.A4252.Vec 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (x + s • v) p)
      (∑ i : Fin 3, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, mul_zero,
      Finset.sum_const_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    have hsum :
        (fun s : ℝ => MvPolynomial.eval (x + s • v) (p + q)) =
        (fun s : ℝ => MvPolynomial.eval (x + s • v) p + MvPolynomial.eval (x + s • v) q) := by
      ext s; exact map_add _ p q
    rw [hsum]
    have hder :
        (∑ i : Fin 3, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i (p + q))) =
        (∑ i : Fin 3, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i p)) +
        (∑ i : Fin 3, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_add, mul_add]
    rw [hder]
    exact hp.add hq
  | mul_X p k hp =>
    have hprod :
        (fun s : ℝ => MvPolynomial.eval (x + s • v) (p * MvPolynomial.X k)) =
        (fun s : ℝ => MvPolynomial.eval (x + s • v) p * (x k + s * v k)) := by
      ext s
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hprod]
    have hlin : HasDerivAt (fun s : ℝ => x k + s * v k) (v k) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * v k) (1 * v k) t := (hasDerivAt_id t).mul_const (v k)
      simpa using h1.const_add (x k)
    have hmul := hp.mul hlin
    have hder :
        (∑ i : Fin 3, v i * MvPolynomial.eval (x + t • v)
          (MvPolynomial.pderiv i (p * MvPolynomial.X k))) =
        (∑ i : Fin 3, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i p)) *
          (x k + t * v k) + MvPolynomial.eval (x + t • v) p * v k := by
      have hterm : ∀ i : Fin 3,
          v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i (p * MvPolynomial.X k)) =
          (v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i p)) * (x k + t * v k) +
          if i = k then MvPolynomial.eval (x + t • v) p * v k else 0 := by
        intro i
        rw [Derivation.leibniz, MvPolynomial.pderiv_X]
        by_cases hik : i = k
        · subst hik
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · have hki : k ≠ i := Ne.symm hik
          simp [hik, hki, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
      simp
    rw [hder]
    exact hmul

private lemma line_vanish_grad_and_hess (p : Audit.A4252.Poly3) (x v : Audit.A4252.Vec 3)
    (hvan : ∀ t : ℝ, MvPolynomial.eval (x + t • v) p = 0) :
    Audit.A4252.tangentDot (Audit.A4252.polyGradient p x) v = 0 ∧
    Audit.A4252.secondDerivative p x v v = 0 := by
  have hfirst : ∀ t : ℝ,
      (∑ i : Fin 3, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i p)) = 0 := by
    intro t
    have h1 := hasDerivAt_eval_line p x v t
    have h0 : HasDerivAt (fun s : ℝ => MvPolynomial.eval (x + s • v) p) 0 t := by
      have hfun : (fun s : ℝ => MvPolynomial.eval (x + s • v) p) = fun _ => (0 : ℝ) :=
        funext hvan
      rw [hfun]
      exact hasDerivAt_const t 0
    exact h1.unique h0
  have hgrad0 : Audit.A4252.tangentDot (Audit.A4252.polyGradient p x) v = 0 := by
    have h := hfirst 0
    simp only [zero_smul, add_zero] at h
    unfold Audit.A4252.tangentDot Audit.A4252.polyGradient Audit.A4252.gradComponent
    simp [Fin.sum_univ_three] at h ⊢
    linarith
  have hsecond : HasDerivAt
      (fun s : ℝ => ∑ i : Fin 3, v i * MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv i p))
      (∑ i : Fin 3, v i * ∑ j : Fin 3, v j *
        MvPolynomial.eval (x + (0 : ℝ) • v) (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))) 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun s : ℝ => v i * MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv i p))
          (v i * ∑ j : Fin 3, v j *
            MvPolynomial.eval (x + (0 : ℝ) • v) (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))) 0 := by
      intro i _
      exact (hasDerivAt_eval_line (MvPolynomial.pderiv i p) x v 0).const_mul (v i)
    have hsum := HasDerivAt.fun_sum hterm
    simpa using hsum
  have hzero2 : HasDerivAt
      (fun s : ℝ => ∑ i : Fin 3, v i * MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv i p))
      0 0 := by
    have hfun :
        (fun s : ℝ => ∑ i : Fin 3, v i * MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv i p)) =
        fun _ => (0 : ℝ) := funext hfirst
    rw [hfun]
    exact hasDerivAt_const 0 0
  have hhess0 := hsecond.unique hzero2
  simp only [zero_smul, add_zero] at hhess0
  refine ⟨hgrad0, ?_⟩
  unfold Audit.A4252.secondDerivative
  rw [← hhess0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma secondDerivative_symm (p : Audit.A4252.Poly3) (x v w : Audit.A4252.Vec 3) :
    Audit.A4252.secondDerivative p x v w = Audit.A4252.secondDerivative p x w v := by
  unfold Audit.A4252.secondDerivative
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_comm]
  ring

private lemma secondDerivative_linear_combo (p : Audit.A4252.Poly3)
    (x v₁ v₂ : Audit.A4252.Vec 3) (c₁ c₂ d₁ d₂ : ℝ) :
    Audit.A4252.secondDerivative p x (c₁ • v₁ + c₂ • v₂) (d₁ • v₁ + d₂ • v₂) =
      c₁ * d₁ * Audit.A4252.secondDerivative p x v₁ v₁ +
      (c₁ * d₂ + c₂ * d₁) * Audit.A4252.secondDerivative p x v₁ v₂ +
      c₂ * d₂ * Audit.A4252.secondDerivative p x v₂ v₂ := by
  have hsym := secondDerivative_symm p x v₁ v₂
  unfold Audit.A4252.secondDerivative at hsym ⊢
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsym ⊢
  linear_combination -(c₂ * d₁) * hsym

private lemma line_dir_indep_of_ne {x : Audit.A4252.Vec 3}
    {l₁ l₂ : Audit.A4252.GeoLine 3} (hne : l₁ ≠ l₂)
    (hx1 : x ∈ l₁.val) (hx2 : x ∈ l₂.val)
    {v₁ v₂ : Audit.A4252.Vec 3} (hv1 : v₁ ∈ l₁.val.direction) (hv2 : v₂ ∈ l₂.val.direction)
    (hv1ne : v₁ ≠ 0) (hv2ne : v₂ ≠ 0) :
    ∀ c : ℝ, v₁ ≠ c • v₂ := by
  intro c hc
  have hspan1 : Submodule.span ℝ {v₁} = l₁.val.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv1)
    · rw [finrank_span_singleton hv1ne, l₁.property]
  have hspan2 : Submodule.span ℝ {v₂} = l₂.val.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv2)
    · rw [finrank_span_singleton hv2ne, l₂.property]
  have hdir : l₁.val.direction = l₂.val.direction := by
    rw [← hspan1, ← hspan2]
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff, hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v₂))
    · rw [finrank_span_singleton hv1ne, finrank_span_singleton hv2ne]
  have heq : l₁.val = l₂.val :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir ⟨x, hx1⟩
      (by
        intro y hy
        have hsub : y -ᵥ x ∈ l₁.val.direction := AffineSubspace.vsub_mem_direction hy hx1
        rw [hdir] at hsub
        have := AffineSubspace.vadd_mem_of_mem_direction hsub hx2
        simpa using this)
  exact hne (Subtype.ext heq)

private lemma exists_nonzero_dir (l : Audit.A4252.GeoLine 3) :
    ∃ v : Audit.A4252.Vec 3, v ∈ l.val.direction ∧ v ≠ 0 := by
  have hne : l.val.direction ≠ ⊥ := by
    intro hbot
    have h0 := l.property
    rw [hbot, finrank_bot] at h0
    norm_num at h0
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hv, hv0⟩
  exact ⟨v, hv, hv0⟩

theorem prove_claim_30 : Audit.A4252.claim_30 := by
  classical
  intro p L S x hx
  simp only [Audit.A4252.primeSurfacePoints, Audit.A4252.surfacePoints,
    Finset.mem_filter] at hx
  rcases hx with ⟨⟨_, hpx⟩, h3⟩
  by_cases hcrit : Audit.A4252.CriticalPoint p x
  · exact Or.inl hcrit
  · right
    refine ⟨⟨hpx, hcrit⟩, ?_⟩
    set F := (Audit.A4252.surfaceLines p L).filter fun l => x ∈ l.val
    have hF3 : 3 ≤ F.card := h3
    have hF1 : 0 < F.card := by omega
    rcases Finset.card_pos.mp hF1 with ⟨l₁, hl₁⟩
    have hF2 : 0 < (F.erase l₁).card := by
      rw [Finset.card_erase_of_mem hl₁]; omega
    rcases Finset.card_pos.mp hF2 with ⟨l₂, hl₂⟩
    have hF3' : 0 < ((F.erase l₁).erase l₂).card := by
      rw [Finset.card_erase_of_mem hl₂, Finset.card_erase_of_mem hl₁]; omega
    rcases Finset.card_pos.mp hF3' with ⟨l₃, hl₃⟩
    have hl2_ne_1 : l₂ ≠ l₁ := (Finset.mem_erase.mp hl₂).1
    have hl2_mem : l₂ ∈ F := (Finset.mem_erase.mp hl₂).2
    have hl3_ne_2 : l₃ ≠ l₂ := (Finset.mem_erase.mp hl₃).1
    have hl3_ne_1 : l₃ ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl₃).2).1
    have hl3_mem : l₃ ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hl₃).2).2
    have extract : ∀ l ∈ F, x ∈ l.val ∧ Audit.A4252.lineSubsetZero p l := by
      intro l hl
      simp only [F, Audit.A4252.surfaceLines, Finset.mem_filter] at hl
      exact ⟨hl.2, hl.1.2⟩
    rcases extract l₁ hl₁ with ⟨hx1, hsub1⟩
    rcases extract l₂ hl2_mem with ⟨hx2, hsub2⟩
    rcases extract l₃ hl3_mem with ⟨hx3, hsub3⟩
    rcases exists_nonzero_dir l₁ with ⟨v₁, hv₁, hv₁0⟩
    rcases exists_nonzero_dir l₂ with ⟨v₂, hv₂, hv₂0⟩
    rcases exists_nonzero_dir l₃ with ⟨v₃, hv₃, hv₃0⟩
    have hvan : ∀ (l : Audit.A4252.GeoLine 3) (v : Audit.A4252.Vec 3),
        x ∈ l.val → v ∈ l.val.direction → Audit.A4252.lineSubsetZero p l →
        ∀ t : ℝ, MvPolynomial.eval (x + t • v) p = 0 := by
      intro l v hxl hvl hsub t
      apply hsub
      have hmem := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hvl) hxl
      simpa [vadd_eq_add, add_comm] using hmem
    rcases line_vanish_grad_and_hess p x v₁ (hvan l₁ v₁ hx1 hv₁ hsub1) with ⟨hg1, hh1⟩
    rcases line_vanish_grad_and_hess p x v₂ (hvan l₂ v₂ hx2 hv₂ hsub2) with ⟨hg2, hh2⟩
    rcases line_vanish_grad_and_hess p x v₃ (hvan l₃ v₃ hx3 hv₃ hsub3) with ⟨hg3, hh3⟩
    have h12 : ∀ c : ℝ, v₁ ≠ c • v₂ :=
      line_dir_indep_of_ne (Ne.symm hl2_ne_1) hx1 hx2 hv₁ hv₂ hv₁0 hv₂0
    have h31 : ∀ c : ℝ, v₃ ≠ c • v₁ :=
      line_dir_indep_of_ne hl3_ne_1 hx3 hx1 hv₃ hv₁ hv₃0 hv₁0
    have h32 : ∀ c : ℝ, v₃ ≠ c • v₂ :=
      line_dir_indep_of_ne hl3_ne_2 hx3 hx2 hv₃ hv₂ hv₃0 hv₂0
    let g := Audit.A4252.polyGradient p x
    let dotMap : Audit.A4252.Vec 3 →ₗ[ℝ] ℝ :=
      { toFun := fun w => Audit.A4252.tangentDot g w
        map_add' := fun u w => by
          unfold Audit.A4252.tangentDot
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply]
          ring
        map_smul' := fun r w => by
          unfold Audit.A4252.tangentDot
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    have hdot_surj : LinearMap.range dotMap = ⊤ := by
      rw [eq_top_iff]
      intro r _
      have hg_ne : g ≠ 0 := hcrit
      have hdot_gg : Audit.A4252.tangentDot g g ≠ 0 := by
        intro h0
        apply hg_ne
        ext i
        unfold Audit.A4252.tangentDot at h0
        simp only [Fin.sum_univ_three] at h0
        have hg0' : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
        have hg1' : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
        have hg2' : g 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
        fin_cases i <;> simpa using ‹_›
      refine ⟨(r / Audit.A4252.tangentDot g g) • g, ?_⟩
      rw [map_smul]
      change (r / Audit.A4252.tangentDot g g) * Audit.A4252.tangentDot g g = r
      exact div_mul_cancel₀ r hdot_gg
    have hker_dim : Module.finrank ℝ (LinearMap.ker dotMap) = 2 := by
      have h := LinearMap.finrank_range_add_finrank_ker dotMap
      rw [hdot_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have hv12_indep : LinearIndependent ℝ ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hlin : c 0 • v₁ + c 1 • v₂ = 0 := by
        simpa [Fin.sum_univ_two] using hc
      by_cases hc0 : c 0 = 0
      · have h1 : c 1 • v₂ = 0 := by simpa [hc0] using hlin
        have hc1 : c 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv₂0
        intro i; fin_cases i <;> assumption
      · exfalso
        have : v₁ = (-(c 1 / c 0)) • v₂ := by
          have h1 : c 0 • v₁ = -(c 1 • v₂) := eq_neg_of_add_eq_zero_left hlin
          have h2 : (c 0)⁻¹ • (c 0 • v₁) = (c 0)⁻¹ • (-(c 1 • v₂)) :=
            congrArg ((c 0)⁻¹ • ·) h1
          rw [inv_smul_smul₀ hc0, smul_neg, smul_smul, ← neg_smul] at h2
          convert h2 using 2
          ring
        exact h12 (-(c 1 / c 0)) this
    have hspan_eq : Submodule.span ℝ (Set.range ![v₁, v₂]) = LinearMap.ker dotMap := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro y ⟨i, rfl⟩
        fin_cases i
        · exact hg1
        · exact hg2
      · rw [finrank_span_eq_card hv12_indep, Fintype.card_fin, hker_dim]
    have hdecomp : ∀ w : Audit.A4252.Vec 3, Audit.A4252.tangentDot g w = 0 →
        ∃ a b : ℝ, w = a • v₁ + b • v₂ := by
      intro w hw
      have hmem : w ∈ Submodule.span ℝ (Set.range ![v₁, v₂]) := by
        rw [hspan_eq]; exact hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      refine ⟨c 0, c 1, ?_⟩
      simpa [Fin.sum_univ_two] using hc.symm
    rcases hdecomp v₃ hg3 with ⟨a, b, hv3_eq⟩
    have ha0 : a ≠ 0 := by
      intro ha
      rw [ha, zero_smul, zero_add] at hv3_eq
      exact h32 b hv3_eq
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, zero_smul, add_zero] at hv3_eq
      exact h31 a hv3_eq
    have h12_hess : Audit.A4252.secondDerivative p x v₁ v₂ = 0 := by
      have h := secondDerivative_linear_combo p x v₁ v₂ a b a b
      rw [← hv3_eq, hh3, hh1, hh2] at h
      have h2ab : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha0) hb0
      have hprod : (2 * a * b) * Audit.A4252.secondDerivative p x v₁ v₂ = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left h2ab
    intro v w hv hw
    rcases hdecomp v hv with ⟨c₁, c₂, rfl⟩
    rcases hdecomp w hw with ⟨d₁, d₂, rfl⟩
    rw [secondDerivative_linear_combo, hh1, hh2, h12_hess]
    ring

private lemma lineThrough_z_eq {a b c d : ℝ} {z : Audit.A4252.Vec 3}
    (hz : z ∈ Audit.A4252.lineThrough ![a, b, 0] ![c, d, 1]) :
    z = (1 - z 2) • ![a, b, 0] + z 2 • ![c, d, 1] := by
  rcases hz with ⟨t, rfl⟩
  have h2 : ((1 - t) • ![a, b, 0] + t • ![c, d, 1] : Audit.A4252.Vec 3) 2 = t := by
    simp
  rw [h2]

private lemma lineThrough_eq_of_two_pts {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    {z₁ z₂ : Audit.A4252.Vec 3} (hne : z₁ ≠ z₂)
    (h11 : z₁ ∈ Audit.A4252.lineThrough ![a₁, b₁, 0] ![c₁, d₁, 1])
    (h12 : z₁ ∈ Audit.A4252.lineThrough ![a₂, b₂, 0] ![c₂, d₂, 1])
    (h21 : z₂ ∈ Audit.A4252.lineThrough ![a₁, b₁, 0] ![c₁, d₁, 1])
    (h22 : z₂ ∈ Audit.A4252.lineThrough ![a₂, b₂, 0] ![c₂, d₂, 1]) :
    Audit.A4252.lineThrough ![a₁, b₁, 0] ![c₁, d₁, 1] =
      Audit.A4252.lineThrough ![a₂, b₂, 0] ![c₂, d₂, 1] := by
  have hz1_1 := lineThrough_z_eq h11
  have hz1_2 := lineThrough_z_eq h12
  have hz2_1 := lineThrough_z_eq h21
  have hz2_2 := lineThrough_z_eq h22
  have ht_ne : z₁ 2 ≠ z₂ 2 := by
    intro hteq
    apply hne
    rw [hz1_1, hz2_1, hteq]
  have hcoord : ∀ i : Fin 3,
      ![a₁, b₁, 0] i = ![a₂, b₂, 0] i ∧ ![c₁, d₁, 1] i = ![c₂, d₂, 1] i := by
    intro i
    have e1 := congrFun (hz1_1.symm.trans hz1_2) i
    have e2 := congrFun (hz2_1.symm.trans hz2_2) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    have hdiff : (z₁ 2 - z₂ 2) *
        ((![c₁, d₁, 1] i - ![a₁, b₁, 0] i) - (![c₂, d₂, 1] i - ![a₂, b₂, 0] i)) = 0 := by
      linarith
    have hslope : ![c₁, d₁, 1] i - ![a₁, b₁, 0] i = ![c₂, d₂, 1] i - ![a₂, b₂, 0] i := by
      have h0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht_ne)
      linarith
    have hA0 : ![a₁, b₁, 0] i = ![a₂, b₂, 0] i := by
      linear_combination e1 - z₁ 2 * hslope
    exact ⟨hA0, by linarith⟩
  have hA : (![a₁, b₁, 0] : Audit.A4252.Vec 3) = ![a₂, b₂, 0] := funext fun i => (hcoord i).1
  have hC : (![c₁, d₁, 1] : Audit.A4252.Vec 3) = ![c₂, d₂, 1] := funext fun i => (hcoord i).2
  rw [hA, hC]

private lemma gridRichPointSet_finite (S k : ℕ) (hk : 2 ≤ k) :
    (Audit.A4252.gridRichPointSet S k).Finite := by
  classical
  let lineOf : (ℕ × ℕ) × (ℕ × ℕ) → Set (Audit.A4252.Vec 3) := fun q =>
    Audit.A4252.lineThrough ![(q.1.1 : ℝ), (q.1.2 : ℝ), 0] ![(q.2.1 : ℝ), (q.2.2 : ℝ), 1]
  have hsub : Audit.A4252.gridRichPointSet S k ⊆
      ⋃ p ∈ (Audit.A4252.gridQuadruples S).product (Audit.A4252.gridQuadruples S),
        if lineOf p.1 ≠ lineOf p.2 then lineOf p.1 ∩ lineOf p.2 else ∅ := by
    intro x hx
    simp only [Audit.A4252.gridRichPointSet, Set.mem_ofPred_eq] at hx
    set Lx : Set (Set (Audit.A4252.Vec 3)) :=
      {l | ∃ q ∈ Audit.A4252.gridQuadruples S, l = lineOf q ∧ x ∈ l}
    have hLx_fin : Lx.Finite := by
      apply ((Audit.A4252.gridQuadruples S).finite_toSet.image lineOf).subset
      rintro l ⟨q, hq, rfl, _⟩
      exact ⟨q, hq, rfl⟩
    have hcard : 2 ≤ Lx.ncard := le_trans hk hx
    have h1 : 1 < hLx_fin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card Lx hLx_fin]
      omega
    rcases Finset.one_lt_card.mp h1 with ⟨l₁, hl₁', l₂, hl₂', hlne⟩
    have hl₁ : l₁ ∈ Lx := (Set.Finite.mem_toFinset hLx_fin).mp hl₁'
    have hl₂ : l₂ ∈ Lx := (Set.Finite.mem_toFinset hLx_fin).mp hl₂'
    rcases hl₁ with ⟨q₁, hq₁, rfl, hx₁⟩
    rcases hl₂ with ⟨q₂, hq₂, rfl, hx₂⟩
    simp only [Set.mem_iUnion]
    refine ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁, hq₂⟩, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hlne h)]
    exact ⟨hx₁, hx₂⟩
  apply Set.Finite.subset _ hsub
  apply Set.Finite.biUnion ((Audit.A4252.gridQuadruples S).product (Audit.A4252.gridQuadruples S)).finite_toSet
  intro p _
  split_ifs with hne
  · apply Set.Subsingleton.finite
    intro z₁ hz₁ z₂ hz₂
    by_contra hz_ne
    exact hne (lineThrough_eq_of_two_pts hz_ne hz₁.1 hz₁.2 hz₂.1 hz₂.2)
  · exact Set.finite_empty

private lemma exists_mul_mod_eq {p q r : ℕ} (hcop : Nat.Coprime p q) (hq : 0 < q) (hr : r < q) :
    ∃ x : ℕ, x < q ∧ (p * x) % q = r := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let u : ZMod q := (Nat.gcdA p q : ℤ)
  have hpu : ((p : ℕ) : ZMod q) * u = 1 := by
    have hbez : (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
      have := Nat.gcd_eq_gcd_ab p q
      rw [hcop.gcd_eq_one] at this
      simpa using this.symm
    have hmod := congrArg (Int.cast (R := ZMod q)) hbez
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      ZMod.natCast_self, zero_mul, add_zero] at hmod
    exact hmod
  let x : ℕ := (u * (r : ZMod q)).val
  refine ⟨x, ZMod.val_lt _, ?_⟩
  have hcast : ((p * x : ℕ) : ZMod q) = (r : ZMod q) := by
    rw [Nat.cast_mul]
    have hx : (x : ZMod q) = u * (r : ZMod q) := ZMod.natCast_zmod_val _
    rw [hx, ← mul_assoc, hpu, one_mul]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hval
  exact hval

private lemma sum_inv_sq_le (Q : ℕ) :
    (∑ d ∈ Finset.Icc 2 Q, (1 : ℝ) / ((d : ℝ) ^ 2)) ≤ 25 / 36 := by
  have htail : ∀ n : ℕ,
      (∑ d ∈ Finset.Icc 4 (n + 3), (1 : ℝ) / ((d : ℝ) ^ 2)) ≤ 1 / 3 - 1 / ((n + 3 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have : Finset.Icc 4 3 = ∅ := by decide
      rw [this]
      norm_num
    | succ m ih =>
      have hsplit : Finset.Icc 4 (m + 1 + 3) = insert (m + 4) (Finset.Icc 4 (m + 3)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 4 ∉ Finset.Icc 4 (m + 3) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
      have hm4 : (0 : ℝ) < ((m + 4 : ℕ) : ℝ) := by positivity
      have hcast : ((m + 1 + 3 : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) := by push_cast; ring
      have hcast2 : ((m + 4 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hstep : (1 : ℝ) / ((m + 4 : ℕ) : ℝ) ^ 2 ≤
          1 / ((m + 3 : ℕ) : ℝ) - 1 / ((m + 4 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (ne_of_gt hm3) (ne_of_gt hm4)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hcast2]
      linarith
  by_cases hQ : Q ≤ 3
  · interval_cases Q
    · have : Finset.Icc 2 0 = ∅ := by decide
      rw [this]; norm_num
    · have : Finset.Icc 2 1 = ∅ := by decide
      rw [this]; norm_num
    · have : Finset.Icc 2 2 = {2} := by decide
      rw [this]; norm_num
    · have : Finset.Icc 2 3 = {2, 3} := by decide
      rw [this]; norm_num
  · have hQ4 : 4 ≤ Q := by omega
    have hsplit : Finset.Icc 2 Q = insert 2 (insert 3 (Finset.Icc 4 Q)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2not : (2 : ℕ) ∉ insert 3 (Finset.Icc 4 Q) := by simp
    have h3not : (3 : ℕ) ∉ Finset.Icc 4 Q := by simp
    rw [hsplit, Finset.sum_insert h2not, Finset.sum_insert h3not]
    have hQeq : Q = (Q - 3) + 3 := by omega
    have ht := htail (Q - 3)
    rw [← hQeq] at ht
    have hpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hinv_pos : (0 : ℝ) < (Q : ℝ)⁻¹ := inv_pos.mpr hpos
    norm_num at ht ⊢
    linarith [ht, hinv_pos]

private lemma coprime_pairs_lower_bound (Q : ℕ) (hQ : 2 ≤ Q) :
    ((Q : ℝ) ^ 2) / 400 ≤
      ((((Finset.Ioc (Q / 2) Q).sigma fun q =>
        (Finset.Ico 1 q).filter fun p => Nat.Coprime p q).card) : ℝ) := by
  classical
  set good := (Finset.Ioc (Q / 2) Q).sigma fun q =>
    (Finset.Ico 1 q).filter fun p => Nat.Coprime p q
  by_cases hsmall : Q ≤ 20
  · have hmem : (⟨Q, 1⟩ : Σ _ : ℕ, ℕ) ∈ good := by
      simp only [good, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, le_rfl⟩, ⟨le_rfl, by omega⟩, Nat.coprime_one_left Q⟩
    have h1 : 1 ≤ good.card := Finset.one_le_card.mpr ⟨⟨Q, 1⟩, hmem⟩
    have h1r : (1 : ℝ) ≤ (good.card : ℝ) := by exact_mod_cast h1
    have hQ20 : (Q : ℝ) ≤ 20 := by exact_mod_cast hsmall
    nlinarith
  · have hQ21 : 21 ≤ Q := by omega
    set allPairs := (Finset.Ioc (Q / 2) Q).sigma fun q => Finset.Ico 1 q
    set bad := allPairs.filter fun pq => ¬ Nat.Coprime pq.2 pq.1
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [good, Finset.mem_sigma, Finset.mem_filter] at hx1
      simp only [bad, Finset.mem_filter] at hx2
      exact hx2.2 hx1.2.2
    have hunion : good ∪ bad = allPairs := by
      ext ⟨q, p⟩
      simp only [Finset.mem_union, good, bad, allPairs, Finset.mem_sigma, Finset.mem_filter]
      tauto
    have hcard_all : good.card + bad.card = allPairs.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hall_ge : (3 : ℝ) / 8 * (Q : ℝ) ^ 2 - (Q : ℝ) / 2 ≤ (allPairs.card : ℝ) := by
      have hall_sum : allPairs.card = ∑ q ∈ Finset.Ioc (Q / 2) Q, (q - 1) := by
        simp only [allPairs, Finset.card_sigma, Nat.card_Ico]
      have h2sum : 2 * (∑ q ∈ Finset.Ioc (Q / 2) Q, (q - 1)) =
          (Q - Q / 2) * (Q + Q / 2 - 1) := by
        have hstep : ∀ n m : ℕ, 1 ≤ m → m ≤ n →
            2 * (∑ q ∈ Finset.Ioc m n, (q - 1)) = (n - m) * (n + m - 1) := by
          intro n m hm1 hmn
          induction n with
          | zero => omega
          | succ k ih =>
            by_cases hmk : m = k + 1
            · subst hmk; simp
            · have hle : m ≤ k := by omega
              have hsplit : Finset.Ioc m (k + 1) = insert (k + 1) (Finset.Ioc m k) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              have hnot : k + 1 ∉ Finset.Ioc m k := by simp
              rw [hsplit, Finset.sum_insert hnot, mul_add, ih hle]
              have hk1 : k + 1 - 1 = k := by omega
              rw [hk1]
              have h1 : 1 ≤ k + m := by omega
              have h2 : 1 ≤ k + 1 + m := by omega
              have h3 : m ≤ k + 1 := by omega
              zify [hle, h3, h1, h2]
              ring
        exact hstep Q (Q / 2) (by omega) (Nat.div_le_self Q 2)
      rw [hall_sum]
      have hcast : (2 : ℝ) * ((∑ q ∈ Finset.Ioc (Q / 2) Q, (q - 1) : ℕ) : ℝ) =
          (((Q - Q / 2 : ℕ) : ℝ) * ((Q + Q / 2 - 1 : ℕ) : ℝ)) := by
        exact_mod_cast h2sum
      have hsub1 : ((Q - Q / 2 : ℕ) : ℝ) = (Q : ℝ) - ((Q / 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.div_le_self Q 2)]
      have hsub2 : ((Q + Q / 2 - 1 : ℕ) : ℝ) = (Q : ℝ) + ((Q / 2 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hdiv_le : ((Q / 2 : ℕ) : ℝ) ≤ (Q : ℝ) / 2 := by
        have : 2 * (Q / 2) ≤ Q := Nat.mul_div_le Q 2
        have : (2 : ℝ) * ((Q / 2 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_ge : (Q : ℝ) / 2 - 1 / 2 ≤ ((Q / 2 : ℕ) : ℝ) := by
        have : Q ≤ 2 * (Q / 2) + 1 := by omega
        have : (Q : ℝ) ≤ 2 * ((Q / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      rw [hsub1, hsub2] at hcast
      nlinarith
    have hbad_le : (bad.card : ℝ) ≤ (25 / 72 : ℝ) * (Q : ℝ) ^ 2 := by
      let multPairs : ℕ → Finset (Σ _ : ℕ, ℕ) := fun d =>
        ((Finset.Icc 1 (Q / d)).sigma fun q' => Finset.Ico 1 q').image
          fun qp => ⟨d * qp.1, d * qp.2⟩
      have hbad_sub : bad ⊆ (Finset.Icc 2 Q).biUnion multPairs := by
        intro ⟨q, p⟩ hpq
        simp only [bad, allPairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ioc,
          Finset.mem_Ico] at hpq
        rcases hpq with ⟨⟨⟨hqlo, hqhi⟩, ⟨hplo, hphi⟩⟩, hncop⟩
        set d := Nat.gcd p q
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q (by omega)
        have hd_ge2 : 2 ≤ d := by
          by_contra hlt
          have hd1 : d = 1 := by omega
          exact hncop hd1
        have hd_leQ : d ≤ Q := le_trans (Nat.gcd_le_right p (by omega)) hqhi
        have hdp : d ∣ p := Nat.gcd_dvd_left p q
        have hdq : d ∣ q := Nat.gcd_dvd_right p q
        rcases hdp with ⟨p', hp'⟩
        rcases hdq with ⟨q', hq'⟩
        rw [Finset.mem_biUnion]
        refine ⟨d, Finset.mem_Icc.mpr ⟨hd_ge2, hd_leQ⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨⟨q', p'⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]
          have hq'le : q' ≤ Q / d := by
            rw [Nat.le_div_iff_mul_le hd_pos, mul_comm, ← hq']
            exact hqhi
          have hq'pos : 1 ≤ q' := by
            by_contra h0
            have : q' = 0 := by omega
            rw [this, mul_zero] at hq'; omega
          have hp'pos : 1 ≤ p' := by
            by_contra h0
            have : p' = 0 := by omega
            rw [this, mul_zero] at hp'; omega
          have hp'lt : p' < q' := by
            by_contra hge
            have : q' ≤ p' := by omega
            have : d * q' ≤ d * p' := Nat.mul_le_mul_left d this
            omega
          exact ⟨⟨hq'pos, hq'le⟩, ⟨hp'pos, hp'lt⟩⟩
        · ext <;> simp [hp', hq']
      have hbad_card : bad.card ≤ ∑ d ∈ Finset.Icc 2 Q, (multPairs d).card :=
        le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
      have hmult_le : ∀ d ∈ Finset.Icc 2 Q,
          ((multPairs d).card : ℝ) ≤ (Q : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) := by
        intro d hd
        have h1 : (multPairs d).card ≤
            ((Finset.Icc 1 (Q / d)).sigma fun q' => Finset.Ico 1 q').card :=
          Finset.card_image_le
        have h2 : ((Finset.Icc 1 (Q / d)).sigma fun q' => Finset.Ico 1 q').card =
            ∑ q' ∈ Finset.Icc 1 (Q / d), (q' - 1) := by
          simp only [Finset.card_sigma, Nat.card_Ico]
        have h3 : 2 * (∑ q' ∈ Finset.Icc 1 (Q / d), (q' - 1)) ≤ (Q / d) * (Q / d) := by
          have htri : ∀ m : ℕ, 2 * (∑ q' ∈ Finset.Icc 1 m, (q' - 1)) ≤ m * m := by
            intro m
            induction m with
            | zero => simp
            | succ n ih =>
              have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
              rw [hsp, Finset.sum_insert hnm, mul_add]
              have : n + 1 - 1 = n := by omega
              rw [this]
              nlinarith
          exact htri (Q / d)
        have hcard_le : 2 * (multPairs d).card ≤ (Q / d) * (Q / d) := by
          omega
        have hcard_r : (2 : ℝ) * ((multPairs d).card : ℝ) ≤
            ((Q / d : ℕ) : ℝ) * ((Q / d : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        have hd_pos : (0 : ℝ) < (d : ℝ) := by
          have := (Finset.mem_Icc.mp hd).1
          positivity
        have hqd_le : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self Q d
        have hqd_nn : (0 : ℝ) ≤ ((Q / d : ℕ) : ℝ) := by positivity
        have hsq : ((Q / d : ℕ) : ℝ) * ((Q / d : ℕ) : ℝ) ≤ ((Q : ℝ) / (d : ℝ)) ^ 2 := by
          nlinarith
        have hdiv : ((Q : ℝ) / (d : ℝ)) ^ 2 = (Q : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
        rw [hdiv] at hsq
        have h2le : (2 : ℝ) * ((multPairs d).card : ℝ) ≤ (Q : ℝ) ^ 2 / (d : ℝ) ^ 2 :=
          le_trans hcard_r hsq
        have hhalf : (Q : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) = ((Q : ℝ) ^ 2 / (d : ℝ) ^ 2) / 2 := by ring
        linarith
      have hsum_le : (bad.card : ℝ) ≤
          ∑ d ∈ Finset.Icc 2 Q, (Q : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) := by
        have hcast : (bad.card : ℝ) ≤ ∑ d ∈ Finset.Icc 2 Q, ((multPairs d).card : ℝ) := by
          exact_mod_cast hbad_card
        exact le_trans hcast (Finset.sum_le_sum hmult_le)
      have hfactor : (∑ d ∈ Finset.Icc 2 Q, (Q : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)) =
          ((Q : ℝ) ^ 2 / 2) * ∑ d ∈ Finset.Icc 2 Q, (1 : ℝ) / (d : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hfactor] at hsum_le
      have hinv := sum_inv_sq_le Q
      nlinarith
    have hcard_r : (good.card : ℝ) + (bad.card : ℝ) = (allPairs.card : ℝ) := by
      exact_mod_cast hcard_all
    have hQ21r : (21 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ21
    nlinarith

private lemma grid_pt_mem_rich {S k Q m q p w1 w2 : ℕ}
    (hS29 : 29 ≤ S) (h14Q : 14 * Q ≤ S)
    (hk_le_m2 : k ≤ m ^ 2) (hmQ_le : m * Q ≤ S / 5)
    (hqhi : q ≤ Q) (hplo : 1 ≤ p) (hphi : p < q) (hcop : Nat.Coprime p q)
    (hw1 : w1 < (S / 10) * q) (hw2 : w2 < (S / 10) * q) :
    ![(((q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w1 : ℕ) : ℝ) / (q : ℝ),
      (((q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w2 : ℕ) : ℝ) / (q : ℝ),
      (p : ℝ) / (q : ℝ)] ∈ Audit.A4252.gridRichPointSet S k := by
  classical
  have hqpos : 0 < q := by omega
  have hq_le_S14 : q ≤ S / 14 := by omega
  have hsolve : ∀ w : ℕ, w < (S / 10) * q →
      ∃ a c : ℕ,
        S / 5 ≤ a ∧ a ≤ 3 * (S / 5) ∧
        2 * (S / 5) ≤ c ∧ c ≤ 4 * (S / 5) ∧
        (q - p) * a + p * c = (q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w := by
    intro w hw
    have ht_lt : w / q < S / 10 := (Nat.div_lt_iff_lt_mul hqpos).mpr hw
    have hrem_lt : w % q < q := Nat.mod_lt w hqpos
    rcases exists_mul_mod_eq hcop hqpos hrem_lt with ⟨x0, hx0_lt, hx0_mod⟩
    have hy0_lt : (p * x0) / q < p :=
      (Nat.div_lt_iff_lt_mul hqpos).mpr (Nat.mul_lt_mul_of_pos_left hx0_lt (by omega))
    have hpx0 : q * ((p * x0) / q) + w % q = p * x0 := by
      rw [← hx0_mod]
      exact Nat.div_add_mod (p * x0) q
    have hw_eq : q * (w / q) + w % q = w := Nat.div_add_mod w q
    generalize ht_eq : w / q = t at ht_lt hw_eq
    generalize hrem_eq : w % q = rem at hrem_lt hpx0 hw_eq
    generalize hy0_eq : (p * x0) / q = y0 at hy0_lt hpx0
    refine ⟨2 * (S / 5) + t - y0, 3 * (S / 5) + t + x0 - y0, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · have hle1 : y0 ≤ 2 * (S / 5) + t := by omega
      have hle2 : y0 ≤ 3 * (S / 5) + t + x0 := by omega
      have hle3 : p ≤ q := by omega
      zify [hle1, hle2, hle3] at hpx0 hw_eq ⊢
      linarith
  rcases hsolve w1 hw1 with ⟨a, c, ha1, ha2, hc1, hc2, hwu1⟩
  rcases hsolve w2 hw2 with ⟨b, d, hb1, hb2, hd1, hd2, hwu2⟩
  let lineRS : ℕ × ℕ → Set (Audit.A4252.Vec 3) := fun rs =>
    Audit.A4252.lineThrough
      ![((a + rs.1 * p : ℕ) : ℝ), ((b + rs.2 * p : ℕ) : ℝ), 0]
      ![((c - rs.1 * (q - p) : ℕ) : ℝ), ((d - rs.2 * (q - p) : ℕ) : ℝ), 1]
  set box := (Finset.range m).product (Finset.range m)
  have hbox_inj : Set.InjOn lineRS (box : Set _) := by
    intro rs₁ _ rs₂ _ hLeq
    have h0mem : ![((a + rs₁.1 * p : ℕ) : ℝ), ((b + rs₁.2 * p : ℕ) : ℝ), 0] ∈ lineRS rs₁ :=
      ⟨0, by ext i; fin_cases i <;> simp⟩
    rw [hLeq] at h0mem
    have hz0 := lineThrough_z_eq h0mem
    have ht0 : (![((a + rs₁.1 * p : ℕ) : ℝ), ((b + rs₁.2 * p : ℕ) : ℝ), 0] :
        Audit.A4252.Vec 3) 2 = 0 := by simp
    rw [ht0] at hz0
    have h00 : ((a + rs₁.1 * p : ℕ) : ℝ) = ((a + rs₂.1 * p : ℕ) : ℝ) := by
      simpa using congrFun hz0 0
    have h01 : ((b + rs₁.2 * p : ℕ) : ℝ) = ((b + rs₂.2 * p : ℕ) : ℝ) := by
      simpa using congrFun hz0 1
    have hr1 : a + rs₁.1 * p = a + rs₂.1 * p := by exact_mod_cast h00
    have hr2 : b + rs₁.2 * p = b + rs₂.2 * p := by exact_mod_cast h01
    have h1 : rs₁.1 = rs₂.1 := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel hr1)
    have h2 : rs₁.2 = rs₂.2 := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel hr2)
    exact Prod.ext h1 h2
  set pt : Audit.A4252.Vec 3 :=
    ![(((q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w1 : ℕ) : ℝ) / (q : ℝ),
      (((q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w2 : ℕ) : ℝ) / (q : ℝ),
      (p : ℝ) / (q : ℝ)]
  set Lx : Set (Set (Audit.A4252.Vec 3)) :=
    {l | ∃ qd ∈ Audit.A4252.gridQuadruples S,
      l = Audit.A4252.lineThrough ![(qd.1.1 : ℝ), (qd.1.2 : ℝ), 0]
        ![(qd.2.1 : ℝ), (qd.2.2 : ℝ), 1] ∧ pt ∈ l}
  have hLx_fin : Lx.Finite := by
    let lineOf : (ℕ × ℕ) × (ℕ × ℕ) → Set (Audit.A4252.Vec 3) := fun qd =>
      Audit.A4252.lineThrough ![(qd.1.1 : ℝ), (qd.1.2 : ℝ), 0]
        ![(qd.2.1 : ℝ), (qd.2.2 : ℝ), 1]
    apply ((Audit.A4252.gridQuadruples S).finite_toSet.image lineOf).subset
    rintro l ⟨qd, hqd, rfl, _⟩
    exact ⟨qd, hqd, rfl⟩
  have himg_sub : (box.image lineRS : Set _) ⊆ Lx := by
    intro l hl
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl) with ⟨⟨r, s⟩, hrs, rfl⟩
    simp only [box, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hrs
    have hrp : r * p ≤ m * Q := Nat.mul_le_mul (le_of_lt hrs.1) (by omega)
    have hsp : s * p ≤ m * Q := Nat.mul_le_mul (le_of_lt hrs.2) (by omega)
    have hrqp : r * (q - p) ≤ m * Q := Nat.mul_le_mul (le_of_lt hrs.1) (by omega)
    have hsqp : s * (q - p) ≤ m * Q := Nat.mul_le_mul (le_of_lt hrs.2) (by omega)
    refine ⟨((a + r * p, b + s * p), (c - r * (q - p), d - s * (q - p))), ?_, rfl, ?_⟩
    · simp only [Audit.A4252.gridQuadruples, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
    · refine ⟨(p : ℝ) / (q : ℝ), ?_⟩
      have hqne : (q : ℝ) ≠ 0 := by positivity
      have hpq_le : p ≤ q := by omega
      have hc_ge : r * (q - p) ≤ c := by omega
      have hd_ge : s * (q - p) ≤ d := by omega
      ext i
      fin_cases i
      · have h1 : (q - p) * (a + r * p) + p * (c - r * (q - p)) =
            (q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w1 := by
          rw [← hwu1]
          zify [hpq_le, hc_ge]
          ring
        have h1r := congrArg (Nat.cast (R := ℝ)) h1
        simp only [pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
          Matrix.cons_val_zero]
        field_simp [hqne]
        push_cast [hpq_le, hc_ge] at h1r ⊢
        linarith
      · have h2 : (q - p) * (b + s * p) + p * (d - s * (q - p)) =
            (q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w2 := by
          rw [← hwu2]
          zify [hpq_le, hd_ge]
          ring
        have h2r := congrArg (Nat.cast (R := ℝ)) h2
        simp only [pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hqne]
        push_cast [hpq_le, hd_ge] at h2r ⊢
        linarith
      · simp [pt]
  simp only [Audit.A4252.gridRichPointSet, Set.mem_ofPred_eq]
  have hcard_le : (box.image lineRS).card ≤ Lx.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg_sub hLx_fin
  rw [Finset.card_image_of_injOn hbox_inj] at hcard_le
  have hbox_card : box.card = m ^ 2 := by simp [box, sq]
  rw [hbox_card] at hcard_le
  exact le_trans hk_le_m2 hcard_le

theorem prove_claim_27 : Audit.A4252.claim_27 := by
  classical
  refine ⟨(1 : ℝ) / 32400000000, by norm_num, ?_⟩
  intro S k hS1 hk2 hkS
  have h400k : 400 * k ≤ S ^ 2 := by
    have h1 : (400 : ℝ) * (k : ℝ) ≤ (S : ℝ) ^ 2 := by linarith
    exact_mod_cast h1
  have hS29 : 29 ≤ S := by
    by_contra hlt
    have : S ≤ 28 := by omega
    have : S ^ 2 ≤ 28 ^ 2 := Nat.pow_le_pow_left this 2
    omega
  set Q : ℕ := Nat.sqrt (S ^ 2 / (100 * k))
  have hQ_ge2 : 2 ≤ Q := by
    have h4 : 4 ≤ S ^ 2 / (100 * k) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have h2sq : 2 ^ 2 ≤ S ^ 2 / (100 * k) := by omega
    exact (Nat.le_sqrt.mpr (by simpa [sq] using h2sq))
  have hQ_ub : 100 * Q ^ 2 * k ≤ S ^ 2 := by
    have h1 : Q ^ 2 ≤ S ^ 2 / (100 * k) := by
      rw [sq]
      exact Nat.sqrt_le (S ^ 2 / (100 * k))
    have h2 : Q ^ 2 * (100 * k) ≤ S ^ 2 := (Nat.le_div_iff_mul_le (by omega)).mp h1
    linarith
  have hQ_lb : S ^ 2 ≤ 225 * Q ^ 2 * k := by
    have hlt : S ^ 2 / (100 * k) < (Q + 1) ^ 2 := by
      have h := Nat.lt_succ_sqrt (S ^ 2 / (100 * k))
      have hsq : (Q + 1) ^ 2 = (Q + 1) * (Q + 1) := sq (Q + 1)
      rw [hsq]
      exact h
    have hle : S ^ 2 / (100 * k) + 1 ≤ (Q + 1) ^ 2 := hlt
    have hSlt : S ^ 2 < (S ^ 2 / (100 * k) + 1) * (100 * k) := by
      have := Nat.div_add_mod (S ^ 2) (100 * k)
      have hmod : S ^ 2 % (100 * k) < 100 * k := Nat.mod_lt _ (by omega)
      nlinarith
    have h1 : S ^ 2 ≤ (Q + 1) ^ 2 * (100 * k) := by
      have : (S ^ 2 / (100 * k) + 1) * (100 * k) ≤ (Q + 1) ^ 2 * (100 * k) :=
        Nat.mul_le_mul_right _ hle
      omega
    have hQ3 : 4 * (Q + 1) ^ 2 ≤ 9 * Q ^ 2 := by nlinarith
    nlinarith
  have h14Q : 14 * Q ≤ S := by
    have h1 : (14 * Q) ^ 2 ≤ S ^ 2 := by nlinarith
    nlinarith
  set m : ℕ := Nat.sqrt k + 1
  have hk_le_m2 : k ≤ m ^ 2 := by
    have hlt : k < m ^ 2 := by
      rw [sq]
      exact Nat.lt_succ_sqrt k
    omega
  have hm2_le : m ^ 2 ≤ 4 * k := by
    have h1 : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
    have h2 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    change (Nat.sqrt k + 1) ^ 2 ≤ 4 * k
    nlinarith
  have hmQ_le : m * Q ≤ S / 5 := by
    have h1 : (5 * (m * Q)) ^ 2 ≤ S ^ 2 := by nlinarith
    have h2 : 5 * (m * Q) ≤ S := by nlinarith
    omega
  set pairs := (Finset.Ioc (Q / 2) Q).sigma fun q =>
    (Finset.Ico 1 q).filter fun p => Nat.Coprime p q
  set idxSet := pairs.sigma fun pq =>
    (Finset.range ((S / 10) * pq.1)).product (Finset.range ((S / 10) * pq.1))
  let ptOf : (Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ) → Audit.A4252.Vec 3 := fun z =>
    let q := z.1.1
    let p := z.1.2
    let w1 := z.2.1
    let w2 := z.2.2
    ![(((q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w1 : ℕ) : ℝ) / (q : ℝ),
      (((q - p) * (2 * (S / 5)) + p * (3 * (S / 5)) + w2 : ℕ) : ℝ) / (q : ℝ),
      (p : ℝ) / (q : ℝ)]
  have hpt_inj : Set.InjOn ptOf (idxSet : Set _) := by
    rintro ⟨⟨q₁, p₁⟩, ⟨w₁, w₁'⟩⟩ hz₁ ⟨⟨q₂, p₂⟩, ⟨w₂, w₂'⟩⟩ hz₂ hEq
    simp only [Finset.mem_coe, idxSet, pairs, Finset.mem_sigma, Finset.mem_Ioc,
      Finset.mem_filter, Finset.mem_Ico, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_range] at hz₁ hz₂
    have hq₁_gt : 0 < q₁ := by omega
    have hq₂_gt : 0 < q₂ := by omega
    have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
    have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by positivity
    have hz2 : (p₁ : ℝ) / (q₁ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ) := by
      simpa [ptOf] using congrFun hEq 2
    have hcross_r : (p₁ : ℝ) * (q₂ : ℝ) = (p₂ : ℝ) * (q₁ : ℝ) := by
      rwa [div_eq_div_iff (ne_of_gt hq₁pos) (ne_of_gt hq₂pos)] at hz2
    have hcross : p₁ * q₂ = p₂ * q₁ := by exact_mod_cast hcross_r
    have hq1_dvd : q₁ ∣ q₂ := by
      have h1 : q₁ ∣ p₁ * q₂ := ⟨p₂, by linarith⟩
      exact hz₁.1.2.2.symm.dvd_of_dvd_mul_left h1
    have hq2_dvd : q₂ ∣ q₁ := by
      have h1 : q₂ ∣ p₂ * q₁ := ⟨p₁, by linarith⟩
      exact hz₂.1.2.2.symm.dvd_of_dvd_mul_left h1
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd hq2_dvd
    subst hqeq
    have hpeq : p₁ = p₂ := Nat.eq_of_mul_eq_mul_right hq₁_gt hcross
    subst hpeq
    have hx0 : (((q₁ - p₁) * (2 * (S / 5)) + p₁ * (3 * (S / 5)) + w₁ : ℕ) : ℝ) / (q₁ : ℝ) =
        (((q₁ - p₁) * (2 * (S / 5)) + p₁ * (3 * (S / 5)) + w₂ : ℕ) : ℝ) / (q₁ : ℝ) := by
      simpa [ptOf] using congrFun hEq 0
    have hx1 : (((q₁ - p₁) * (2 * (S / 5)) + p₁ * (3 * (S / 5)) + w₁' : ℕ) : ℝ) / (q₁ : ℝ) =
        (((q₁ - p₁) * (2 * (S / 5)) + p₁ * (3 * (S / 5)) + w₂' : ℕ) : ℝ) / (q₁ : ℝ) := by
      simpa [ptOf] using congrFun hEq 1
    have hw1_r := (div_left_inj₀ (ne_of_gt hq₁pos)).mp hx0
    have hw2_r := (div_left_inj₀ (ne_of_gt hq₁pos)).mp hx1
    have hw1 : w₁ = w₂ := by
      have : (q₁ - p₁) * (2 * (S / 5)) + p₁ * (3 * (S / 5)) + w₁ =
          (q₁ - p₁) * (2 * (S / 5)) + p₁ * (3 * (S / 5)) + w₂ := by exact_mod_cast hw1_r
      omega
    have hw2 : w₁' = w₂' := by
      have : (q₁ - p₁) * (2 * (S / 5)) + p₁ * (3 * (S / 5)) + w₁' =
          (q₁ - p₁) * (2 * (S / 5)) + p₁ * (3 * (S / 5)) + w₂' := by exact_mod_cast hw2_r
      omega
    subst hw1; subst hw2; rfl
  have hpt_mem : ∀ z ∈ idxSet, ptOf z ∈ Audit.A4252.gridRichPointSet S k := by
    rintro ⟨⟨q, p⟩, ⟨w1, w2⟩⟩ hz
    simp only [idxSet, pairs, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
      Finset.mem_Ico, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hz
    rcases hz with ⟨⟨⟨_, hqhi⟩, ⟨hplo, hphi⟩, hcop⟩, ⟨hw1, hw2⟩⟩
    exact grid_pt_mem_rich hS29 h14Q hk_le_m2 hmQ_le hqhi hplo hphi hcop hw1 hw2
  have hW_sub : (idxSet.image ptOf : Set _) ⊆ Audit.A4252.gridRichPointSet S k := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨z, hz, rfl⟩
    exact hpt_mem z hz
  have hncard_ge : (idxSet.card : ℝ) ≤ (Set.ncard (Audit.A4252.gridRichPointSet S k) : ℝ) := by
    have h1 : (idxSet.image ptOf).card ≤ Set.ncard (Audit.A4252.gridRichPointSet S k) := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hW_sub (gridRichPointSet_finite S k hk2)
    rw [Finset.card_image_of_injOn hpt_inj] at h1
    exact_mod_cast h1
  have hidx_card : idxSet.card = ∑ pq ∈ pairs, ((S / 10) * pq.1) ^ 2 := by
    simp only [idxSet, Finset.card_sigma, Finset.product_eq_sprod, Finset.card_product,
      Finset.card_range, sq]
  have hterm_ge : ∀ pq ∈ pairs,
      ((S : ℝ) / 20) ^ 2 * ((Q : ℝ) / 2) ^ 2 ≤ ((((S / 10) * pq.1) ^ 2 : ℕ) : ℝ) := by
    intro pq hpq
    simp only [pairs, Finset.mem_sigma, Finset.mem_Ioc] at hpq
    have hq_ge : (Q : ℝ) / 2 ≤ (pq.1 : ℝ) := by
      have : Q < 2 * pq.1 := by omega
      have : (Q : ℝ) < 2 * (pq.1 : ℝ) := by exact_mod_cast this
      linarith
    have hS10_ge : (S : ℝ) / 20 ≤ ((S / 10 : ℕ) : ℝ) := by
      have : S ≤ 20 * (S / 10) := by omega
      have : (S : ℝ) ≤ 20 * ((S / 10 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hmul : ((S : ℝ) / 20) * ((Q : ℝ) / 2) ≤ ((S / 10 : ℕ) : ℝ) * (pq.1 : ℝ) :=
      mul_le_mul hS10_ge hq_ge (by positivity) (by positivity)
    have hsq : (((S : ℝ) / 20) * ((Q : ℝ) / 2)) ^ 2 ≤ (((S / 10 : ℕ) : ℝ) * (pq.1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    push_cast
    linarith [show (((S : ℝ) / 20) * ((Q : ℝ) / 2)) ^ 2 = ((S : ℝ) / 20) ^ 2 * ((Q : ℝ) / 2) ^ 2 by ring]
  have hidx_ge : (pairs.card : ℝ) * (((S : ℝ) / 20) ^ 2 * ((Q : ℝ) / 2) ^ 2) ≤
      (idxSet.card : ℝ) := by
    rw [hidx_card, Nat.cast_sum]
    have hsum := Finset.sum_le_sum hterm_ge
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hpairs_ge : (Q : ℝ) ^ 2 / 400 ≤ (pairs.card : ℝ) :=
    coprime_pairs_lower_bound Q hQ_ge2
  have hQlb_r : (S : ℝ) ^ 2 ≤ 225 * (Q : ℝ) ^ 2 * (k : ℝ) := by exact_mod_cast hQ_lb
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hQ4_ge : (S : ℝ) ^ 4 / (50625 * (k : ℝ) ^ 2) ≤ (Q : ℝ) ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq := pow_le_pow_left₀ (by positivity) hQlb_r 2
    linarith [show ((S : ℝ) ^ 2) ^ 2 = (S : ℝ) ^ 4 by ring,
      show (225 * (Q : ℝ) ^ 2 * (k : ℝ)) ^ 2 = (Q : ℝ) ^ 4 * (50625 * (k : ℝ) ^ 2) by ring]
  have hchain : (1 : ℝ) / 32400000000 * (S : ℝ) ^ 6 / (k : ℝ) ^ 2 ≤ (idxSet.card : ℝ) := by
    have h1 : (Q : ℝ) ^ 2 / 400 * (((S : ℝ) / 20) ^ 2 * ((Q : ℝ) / 2) ^ 2) ≤ (idxSet.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hpairs_ge (by positivity)) hidx_ge
    have h2 : (S : ℝ) ^ 2 * (Q : ℝ) ^ 4 / 640000 ≤ (idxSet.card : ℝ) := by
      linarith [show (Q : ℝ) ^ 2 / 400 * (((S : ℝ) / 20) ^ 2 * ((Q : ℝ) / 2) ^ 2) =
        (S : ℝ) ^ 2 * (Q : ℝ) ^ 4 / 640000 by ring]
    have h3 : (S : ℝ) ^ 2 * ((S : ℝ) ^ 4 / (50625 * (k : ℝ) ^ 2)) / 640000 ≤ (idxSet.card : ℝ) := by
      have : (S : ℝ) ^ 2 * ((S : ℝ) ^ 4 / (50625 * (k : ℝ) ^ 2)) ≤ (S : ℝ) ^ 2 * (Q : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hQ4_ge (sq_nonneg _)
      linarith
    have h4 : (S : ℝ) ^ 2 * ((S : ℝ) ^ 4 / (50625 * (k : ℝ) ^ 2)) / 640000 =
        (1 : ℝ) / 32400000000 * (S : ℝ) ^ 6 / (k : ℝ) ^ 2 := by ring
    rwa [h4] at h3
  exact le_trans hchain hncard_ge

end Sub.S9086
