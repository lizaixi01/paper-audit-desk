import Mathlib
import Audit.A3728
import Audit.A3728s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s38

open Audit.A3728 Audit.A3728s38 MeasureTheory Filter Topology

set_option maxHeartbeats 6200000 in
theorem solution : Audit.A3728.claim_38 ↔ Audit.A3728s38.claim_1 := by
  classical
  let b : ClientVector 1 := EuclideanSpace.single 0 1
  have hb : ‖b‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let f := fun x : ClientVector 1 => (1/2 : ℝ) * ‖x‖^2
  have df (x : ClientVector 1) : HasFDerivAt f (innerSL ℝ x) x := by
    have h : HasFDerivAt (fun y : ClientVector 1 => y) (ContinuousLinearMap.id ℝ _) x :=
      hasFDerivAt_id x
    convert h.norm_sq.const_mul (1/2 : ℝ) using 1
    ext v
    simp [two_smul, ContinuousLinearMap.comp_apply] <;> ring
  have cv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a c ha hc he
    have ht : ‖a • x + c • y‖ ≤ a * ‖x‖ + c * ‖y‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc] using
        norm_add_le (a • x) (c • y)
    simp only [f, smul_eq_mul]
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) ht 2
    have h₂ := mul_nonneg (mul_nonneg ha hc) (sq_nonneg (‖x‖-‖y‖))
    have h₃ := congrArg (fun z : ℝ => z * (a * ‖x‖^2 + c * ‖y‖^2)) he
    linarith only [h₁, h₂, h₃]
  have hf0 : f 0 = 0 := by simp [f]
  have hfb : f b = 1/2 := by simp [f, hb]
  have hfpos (x : ClientVector 1) : 0 ≤ f x := by unfold f; positivity
  let r := fun A : ℝ => 1 - 1/A
  let X := fun (A : ℝ) (t : ℕ) => (r A)^t • b
  let Z := fun (A : ℝ) (t : ℕ) => ‖X A t‖^2
  have x0 (A : ℝ) : X A 0 = b := by simp [X]
  have xs (A : ℝ) (t : ℕ) : X A (t+1) = r A • X A t := by
    simp only [X, pow_succ', smul_smul]
  have z0 (A : ℝ) : Z A 0 = 1 := by simp [Z, x0, hb]
  have zs (A : ℝ) (t : ℕ) : Z A (t+1) = (r A)^2 * Z A t := by
    calc
      Z A (t+1) = ‖r A • X A t‖^2 := congrArg (fun x : ClientVector 1 => ‖x‖^2) (xs A t)
      _ = (r A)^2 * Z A t := by
        simp only [Z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have rr {A : ℝ} (hA : 4 ≤ A) : 0 ≤ r A ∧ r A ≤ 1 := by
    have hp : 0 < A := by linarith
    unfold r
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)),
      sub_le_self _ (by positivity)⟩
  have step {A : ℝ} (hA : 4 ≤ A) (t : ℕ) :
      A * (Z A t - Z A (t+1)) = (1+r A) * Z A t := by
    have hp : 0 < A := by linarith
    rw [zs]
    unfold r
    field_simp <;> ring
  have dec {A : ℝ} (hA : 4 ≤ A) (t : ℕ) :
      f (X A (t+1)) ≤ f (X A t) - 1/(2*A) * Z A t := by
    have hp : 0 < A := by linarith
    have hn : 0 ≤ Z A t := sq_nonneg _
    change 1/2 * Z A (t+1) ≤ 1/2 * Z A t - 1/(2*A) * Z A t
    field_simp
    linarith only [step hA t, mul_nonneg (rr hA).1 hn]
  have clockBound {A : ℝ} (hA : 4 ≤ A) (n : ℕ) (hn : Z A n < 1/2) :
      A/4 < (n:ℝ) := by
    have hu (t : ℕ) : Z A t ≤ 1 := by
      induction t with
      | zero => exact (z0 A).le
      | succ t ih =>
        rw [zs]
        exact mul_le_one₀ (pow_le_one₀ (rr hA).1 (rr hA).2) (sq_nonneg _) ih
    have hl (t : ℕ) : A - 2*(t:ℝ) ≤ A * Z A t := by
      induction t with
      | zero => simp [z0]
      | succ t ih =>
        have hu' : (1+r A) * Z A t ≤ 2 * 1 :=
          mul_le_mul (by linarith [(rr hA).2]) (hu t) (sq_nonneg _) (by norm_num)
        push_cast
        linarith only [ih, step hA t, hu']
    linarith only [hl n, mul_lt_mul_of_pos_left hn (show 0 < A by linarith)]
  have transfer (E g : ℕ → ℝ) (s a ε : ℝ) (ha : 0 < a) (he : 0 < ε)
      (hl : ∀ t, s ≤ E t) (hd : ∀ t, E (t+1) ≤ E t - a * g t)
      (D : ℝ) (hD : D = (E 0 - s)/(a*ε)) (n : ℕ)
      (hn : Z (4*(1+D)) n < 1/2) :
      g (hitIterations g ε) < ε ∧ hitIterations g ε ≤ n ∧
        (hitIterations g ε : ℝ) ≤ D := by
    have hp : 0 < a*ε := by positivity
    have h0 : 0 ≤ D := by rw [hD]; exact div_nonneg (sub_nonneg.mpr (hl 0)) hp.le
    have ht : D < (n:ℝ) := by
      have hA : 4 ≤ 4*(1+D) := by linarith
      linarith only [clockBound hA n hn]
    have hs (k : ℕ) : a * ∑ i ∈ Finset.range k, g i ≤ E 0 - E k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith only [ih, hd k]
    have hm : (∑ i ∈ Finset.range n, g i) < ∑ _i ∈ Finset.range n, ε := by
      rw [hD, div_lt_iff₀ hp] at ht
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      apply (mul_lt_mul_iff_right₀ ha).mp
      linarith only [hs n, hl n, ht]
    obtain ⟨j,hj,hg⟩ := Finset.exists_lt_of_sum_lt hm
    let S := {t : ℕ | g t < ε}
    have hj' : j ∈ S := hg
    refine ⟨Nat.sInf_mem (show S.Nonempty from ⟨j,hj'⟩),
      (Nat.sInf_le hj').trans (Finset.mem_range.mp hj).le, ?_⟩
    let k := hitIterations g ε
    have hlo : (k:ℝ)*ε ≤ ∑ i ∈ Finset.range k, g i := by
      calc
        _ = ∑ _i ∈ Finset.range k, ε := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i < sInf S := Finset.mem_range.mp hi
          exact le_of_not_gt (Nat.notMem_of_lt_sInf hi')
    rw [hD, le_div_iff₀ hp]
    change (k:ℝ)*(a*ε) ≤ E 0-s
    linarith only [hs k, hl k, mul_le_mul_of_nonneg_left hlo ha.le]
  constructor
  · intro h
    obtain ⟨C,hC,hT⟩ := h (1/8) (by norm_num)
    have model (A : ℝ) (hA : 4 ≤ A) :
        ∃ n : ℕ, Z A n < 1/2 ∧ (n:ℝ) ≤ 1 + C*A/8 := by
      have hp : 0 < A := by linarith
      let p := fedUniform 1 (by decide)
      let q : FedBatch p 1 := {
        positive := by decide
        samples := ⟨fun _ => 1, fun _ => zero_le_one, Fintype.sum_unique _⟩
        distinct := fun _ _ _ _ _ => Subsingleton.elim _ _
        marginal := by
          intro j i
          have he (s : Fin 1 → Fin 1) : s j = i := Subsingleton.elim _ _
          simp only [fedExpect, Fintype.sum_unique, he, if_true, p, fedUniform] <;> norm_num }
      have constE {I : Type} [Fintype I] (P : FedWeights I) (x : ℝ) :
          fedExpect P (fun _ => x) = x := by
        rw [fedExpect, ← Finset.sum_mul, P.total, one_mul]
      have constM {I : Type} [Fintype I] (P : FedWeights I) (x : ClientVector 1) :
          fedMean P (fun _ => x) = x := by
        rw [fedMean, ← Finset.sum_smul, P.total, one_smul]
      have avg (x : ClientVector 1) (s : Fin 1 → Fin 1) :
          fedAverage q (fun _ => x) s = x := constM _ x
      let run : FedTrajectory (K := 1) p b := {
        outcomes := fun _ => 1
        stateLaw := fun _ => p
        state := fun t _ => X A t
        localPoint := fun t _ _ => X A (t+1)
        draws := fun _ _ => q
        initial := fun _ => x0 A
        tower := by
          intro t test
          simp only [avg, constE] }
      let F := fun _ : Fin 1 => f
      let g := fun (_ : Fin 1) (x : ClientVector 1) => x
      have glob (x : ClientVector 1) : fedGlobal p F x = f x := constE p _
      have hset : fedConvexSetting F g A := by
        intro k
        refine ⟨df, ⟨hp.le, ?_⟩, cv, ?_⟩
        · intro x y
          exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
        · intro x
          refine ⟨ContinuousLinearMap.id ℝ _, hasFDerivAt_id x, ?_⟩
          intro v
          simp [real_inner_self_eq_norm_sq, sq_nonneg]
      have hex : fedExactTrajectory run g (A-1) := by
        intro t a k
        refine ⟨le_rfl, zero_le_one, ?_⟩
        rw [zero_mul]
        change ‖X A (t+1) + (A-1) • (X A (t+1) - X A t)‖ ≤ 0
        have he : r A + (A-1)*(r A-1) = 0 := by unfold r; field_simp <;> ring
        rw [xs]
        have hx : r A • X A t - X A t = (r A-1) • X A t := by
          simpa only [one_smul] using (sub_smul (r A) (1:ℝ) (X A t)).symm
        rw [hx, smul_smul (A-1) (r A-1) (X A t), ← add_smul (r A) ((A-1)*(r A-1)) (X A t), he, zero_smul, norm_zero]
      have hglb : IsGLB (Set.range (fedGlobal p F)) 0 := by
        constructor
        · rintro _ ⟨x,rfl⟩
          rw [glob]
          exact hfpos _
        · intro y hy
          exact hy (show (0:ℝ) ∈ Set.range (fedGlobal p F) from ⟨0, (glob 0).trans hf0⟩)
      have ht := hT 1 1 1 p F g b (A-1) A (1/2) 0 (1/2) run
        (by linarith) hp (by norm_num) (by norm_num) hset hex hglb
        (by rw [glob, hfb, sub_zero])
      have hd := ht (by
        intro t a _
        change fedExpect q.samples (fun s => fedGlobal p F
          (fedAverage q (fun _ => X A (t+1)) s)) ≤
          fedGlobal p F (X A t) - (1/8)/(A*(1/2)^2) *
            ‖fedMean p (fun _ => X A t)‖^2
        simp only [avg, glob, constE, constM]
        rw [show (1/8)/(A*(1/2)^2) = 1/(2*A) by field_simp <;> ring]
        exact dec hA t) (1/2) (by norm_num)
      obtain ⟨T, _, hbound, _, t, ht', hmoment, _⟩ := hd
      refine ⟨t, ?_, ?_⟩
      · change fedExpect p (fun _ => ‖fedMean p (fun _ => X A t)‖^2) < 1/2 at hmoment
        rw [constE, constM] at hmoment
        exact hmoment
      · have hle : (t:ℝ) ≤ T := by exact_mod_cast ht'.le
        linarith only [hle, hbound]
    intro N d p F f' w0 L B Δ s K Ω ms m prob w heq hp ht hcv hL hdiff hsm hK hKN hB hBK hdis hl hglb hΔ hw hi hd
    let E := expectedObjective m f' w
    let g := expectedGradSq m f' w
    let a := 1/(24*L*B^2)
    have hBp : 0 < B := by linarith
    have ha : 0 < a := by unfold a; positivity
    have hlow (t : ℕ) : s ≤ E t := by
      have hi' := integral_mono (integrable_const (μ := m) s) (hi t).1 (fun ω => hl (w t ω))
      rw [integral_const, probReal_univ, one_smul] at hi'
      exact hi'
    have hstart : E 0 - s = Δ := by
      simp only [E, expectedObjective, hw, integral_const, probReal_univ, one_smul]
      exact hΔ.symm
    have hres (ε : ℝ) (he : 0 < ε) :
        g (hitIterations g ε) < ε ∧
        (hitIterations g ε : ℝ) ≤ 24 * (1+C) * (L*B^2*Δ/ε) := by
      let D := (E 0-s)/(a*ε)
      have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hlow 0)) (by positivity)
      have hA : 4 ≤ 4*(1+D) := by linarith
      obtain ⟨n,hn,hub⟩ := model _ hA
      obtain ⟨hh,hk,hs⟩ := transfer E g s a ε ha he hlow hd D rfl n hn
      refine ⟨hh, ?_⟩
      have hratio : D = 24 * (L*B^2*Δ/ε) := by
        unfold D a
        rw [hstart]
        field_simp <;> ring
      rw [mul_right_comm, ← hratio]
      by_cases hsmall : D < 1
      · exact hs.trans (le_mul_of_one_le_right hD (by linarith))
      · have hk' : (hitIterations g ε : ℝ) ≤ n := by exact_mod_cast hk
        have hlarge := le_of_not_gt hsmall
        linarith only [hk', hub, hlarge, mul_le_mul_of_nonneg_left hlarge hC.le, hC]
    refine ⟨fun ε he => (hres ε he).1, Asymptotics.IsBigO.of_bound (24*(1+C)) ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    change ‖(hitIterations g ε : ℝ)‖ ≤ 24*(1+C) * ‖L*B^2*Δ/ε‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    exact (hres ε he).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · intro h c hc
    refine ⟨2*(1+1/c), by positivity, ?_⟩
    intro N K d p F g w0 mu L B s Δ run hmu hL hB hBK hset hex hglb hΔ hd ε he
    let E := fun t => fedExpect (run.stateLaw t) (fun j => fedGlobal p F (run.state t j))
    let G := fedTrajectoryMoment run g
    let a := c/(L*B^2)
    have ha : 0 < a := by unfold a; positivity
    have hlow (t : ℕ) : s ≤ E t := by
      calc
        s = ∑ j, (run.stateLaw t).weight j * s := by
          rw [← Finset.sum_mul, (run.stateLaw t).total, one_mul]
        _ ≤ E t := by
          unfold E fedExpect
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hglb.1 (Set.mem_range_self (run.state t j)))
              ((run.stateLaw t).nonnegative j)
    have hstart : E 0 - s = Δ := by
      simp only [E, fedExpect, run.initial, ← Finset.sum_mul, (run.stateLaw 0).total, one_mul, hΔ]
    have hdesc (t : ℕ) : E (t+1) ≤ E t - a * G t := by
      unfold E G fedTrajectoryMoment
      rw [run.tower t (fedGlobal p F)]
      unfold fedExpect
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hw := (run.stateLaw t).nonnegative i
      rcases hw.eq_or_lt with hw0 | hwpos
      · simp only [← hw0, zero_mul, mul_zero, sub_zero, le_refl]
      · rw [mul_left_comm a, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (hd t i hwpos) hw
    let D := (E 0-s)/(a*ε)
    have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hlow 0)) (by positivity)
    let A := 4*(1+D)
    have hA : 4 ≤ A := by unfold A; linarith
    have hp : 0 < A := by linarith
    let P := fun i : Fin 16 => if i = 0 then (1:ℝ) else 0
    let H := fun _ : Fin 16 => f
    let m : Measure Unit := Measure.dirac ()
    let W := fun t (_ : Unit) => X A t
    haveI : IsProbabilityMeasure m := by unfold m; infer_instance
    have hobj : f = globalObjective P H := by
      funext x
      simp [globalObjective, P, H, ite_mul]
    have hgrad (t : ℕ) : expectedGradSq m f W t = Z A t := by
      change (∫ _ω : Unit, ‖fderiv ℝ f (X A t)‖^2 ∂m) = ‖X A t‖^2
      rw [integral_const, probReal_univ, one_smul, (df (X A t)).fderiv, innerSL_apply_norm]
    have hfun (t : ℕ) : expectedObjective m f W t = f (X A t) := by
      change (∫ _ω : Unit, f (X A t) ∂m) = f (X A t)
      rw [integral_const, probReal_univ, one_smul]
    have hsm (i : Fin 16) (x y : ClientVector 1) :
        ‖fderiv ℝ (H i) x - fderiv ℝ (H i) y‖ ≤ A * ‖x-y‖ := by
      unfold H
      rw [(df x).fderiv, (df y).fderiv, ← map_sub, innerSL_apply_norm]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    have hdis (t : ℕ) (ω : Unit) :
        gradSq f (W t ω) = 0 ∨ (∑ i, P i * gradSq (H i) (W t ω)) ≤
          gradSq f (W t ω) * (2:ℝ)^2 := by
      right
      simp only [P, H, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact le_mul_of_one_le_right (sq_nonneg _) (by norm_num)
    have hdec (t : ℕ) :
        expectedObjective m f W (t+1) ≤ expectedObjective m f W t -
          1/(24*A*2^2) * expectedGradSq m f W t := by
      rw [hfun, hfun, hgrad]
      apply (dec hA t).trans
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (by linarith)) (sq_nonneg _)) _
    have hr := h 16 1 P H f b A 2 (1/2) 0 16 Unit m W hobj
      (by intro i; unfold P; split <;> norm_num) (by simp [P]) (fun _ => cv) hp
      (fun _ x => (df x).differentiableAt) hsm (by decide) le_rfl (by norm_num)
      (by
        rw [show ((16:ℕ):ℝ) = (4:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
        norm_num) hdis hfpos (fun y hy => (hy 0).trans hf0.le)
      (by rw [hfb, sub_zero]) (fun _ => x0 A)
      (fun t => ⟨integrable_const (μ := m) (f (X A t)),
        integrable_const (μ := m) (gradSq f (X A t))⟩) hdec
    let n := hitIterations (expectedGradSq m f W) (1/2)
    have hn : Z A n < 1/2 := by
      rw [← hgrad]
      exact hr.1 (1/2) (by norm_num)
    obtain ⟨hh, _, hk⟩ := transfer E G s a ε ha he hlow hdesc D rfl n hn
    let k := hitIterations G ε
    let R := L*B^2*Δ/ε
    have hratio : D = 1/c * R := by
      unfold D R a
      rw [hstart]
      field_simp <;> ring
    have hΔ0 : 0 ≤ Δ := hstart ▸ sub_nonneg.mpr (hlow 0)
    have hR : 0 ≤ R := by unfold R; positivity
    have hkr : (k:ℝ) ≤ 1/c * R := hk.trans_eq hratio
    refine ⟨k+1, Nat.succ_pos _, ?_, ?_, k, Nat.lt_succ_self _, hh, ?_⟩
    · change ((k+1:ℕ):ℝ) ≤ 1+(2*(1+1/c)/2)*R
      push_cast
      linarith only [hkr, hR]
    · change 1 ≤ R → ((k+1:ℕ):ℝ) ≤ 2*(1+1/c)*R
      intro h1
      push_cast
      linarith only [hkr, h1, mul_nonneg (show 0 ≤ 1/c by positivity) hR]
    · let Y := fun i => ‖fedMean p (fun j => g j (run.state k i))‖^2
      have hsum : (∑ i, (run.stateLaw k).weight i * Y i) <
          ∑ i, (run.stateLaw k).weight i * ε := by
        rw [← Finset.sum_mul, (run.stateLaw k).total, one_mul]
        exact hh
      obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt hsum
      have hpos : 0 < (run.stateLaw k).weight i := by
        apply lt_of_le_of_ne ((run.stateLaw k).nonnegative i)
        intro hz
        rw [← hz, zero_mul, zero_mul] at hi
        exact (lt_irrefl _) hi
      exact ⟨i,hpos,(mul_lt_mul_iff_right₀ hpos).mp hi⟩

end Sub.S3728s38
