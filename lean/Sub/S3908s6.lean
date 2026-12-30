import Mathlib
import Audit.A3908
import Audit.A3908s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3908s6

open MeasureTheory Audit.A3908 Audit.A3908s6
open scoped BigOperators

theorem sqWeighted {N d : ℕ} (p : Fin N → ℝ) (u : Fin N → Vec d) :
    ‖∑ i, p i • u i‖ ^ 2 =
    ∑ i, ∑ j, p i * p j * inner ℝ (u i) (u j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

-- Orthogonality identifies the whole variance functional from its diagonal.
theorem processExpand {Ω : Type} [MeasurableSpace Ω] (prob : Measure Ω)
    {d N K : ℕ} (P : Problem d N) (R : FedProcess Ω d N K)
    (law : NoiseLaw P R prob) (t : ℕ) :
    (∫ ω, ‖gnoise P R t ω‖^2 ∂prob) =
      ∑ i, P.p i ^ 2 * ∫ ω, ‖noise P R t i ω‖ ^ 2 ∂prob := by
  let a (i j : Fin N) (ω : Ω) := P.p i * P.p j * inner ℝ (noise P R t i ω) (noise P R t j ω)
  have hai : ∀ i j, Integrable (a i j) prob :=
    fun i j => (law.inner_integrable t i j).const_mul _
  have expand : ∀ ω, ‖gnoise P R t ω‖^2 = ∑ i, ∑ j, a i j ω :=
    fun ω => sqWeighted P.p (fun i => noise P R t i ω)
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hai i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hai i j), Finset.sum_eq_single i]
  · simp only [a, integral_const_mul, real_inner_self_eq_norm_sq, ← sq]
  · intro j _ h
    simp only [a, integral_const_mul, law.orthogonal t i j h.symm, mul_zero]
  · simp

theorem avgCoord {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]
    [∀ i, Nonempty (D i)] (i : Fin N) (f : D i → ℝ) :
    avgOverData (fun x : (∀ k, D k) => f (x i)) = avgOverData f := by
  let T := (j : {j // j ≠ i}) → D j
  let e := Equiv.piSplitAt i D
  have he : ∑ x : (∀ k, D k), f (x i) = ∑ x : D i × T, f x.1 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hn : (Fintype.card T : ℝ) ≠ 0 := by positivity
  unfold avgOverData
  rw [he, Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hn]

theorem avgCross {N d : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]
    (i j : Fin N) (h : i ≠ j) (u : D i → Vec d) (v : D j → Vec d)
    (hu : ∑ x, u x = 0) :
    avgOverData (fun x : (∀ k, D k) => inner ℝ (u (x i)) (v (x j))) = 0 := by
  let e := Equiv.piSplitAt i D
  unfold avgOverData
  suffices ∑ x : (∀ k, D k), inner ℝ (u (x i)) (v (x j)) = 0 by rw [this, mul_zero]
  rw [← e.symm.sum_comp (fun x => inner ℝ (u (x i)) (v (x j))),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp only [e, Equiv.piSplitAt_symm_apply, dite_eq_right h.symm, dite_eq_left True.intro, ← sum_inner, hu, inner_zero_left]

theorem sampleExpand {N d : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]
    [∀ i, Nonempty (D i)] (p : Fin N → ℝ) (u : (i : Fin N) → D i → Vec d)
    (hu : ∀ i, ∑ x, u i x = 0) :
    avgOverData (fun x : (∀ i, D i) => ‖∑ i, p i • u i (x i)‖ ^ 2) =
      ∑ i, p i ^ 2 * avgOverData (fun j => ‖u i j‖ ^ 2) := by
  have lin {I : Type} [Fintype I] (r : Fin N → I → ℝ) :
      avgOverData (fun x => ∑ i, r i x) = ∑ i, avgOverData (r i) := by
    unfold avgOverData
    rw [Finset.sum_comm, Finset.mul_sum]
  have scale {I : Type} [Fintype I] (a : ℝ) (r : I → ℝ) :
      avgOverData (fun x => a * r x) = a * avgOverData r := by
    unfold avgOverData
    rw [← Finset.mul_sum, mul_left_comm]
  simp_rw [sqWeighted, lin, scale]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq]
    rw [avgCoord (D := D) i (fun x => ‖u i x‖ ^ 2), sq]
  · intro j _ h
    rw [avgCross (D := D) i j h.symm (u i) (u j) (hu i), mul_zero]
  · simp

theorem productExpand {N d : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]
    [∀ i, Nonempty (D i)] (p : Fin N → ℝ)
    (g : (i : Fin N) → Vec d → D i → Vec d) (x : Fin N → Vec d) :
    sampleVariance p g x = ∑ i, p i ^ 2 * localVar g i (x i) := by
  let u (i : Fin N) (z : D i) := g i (x i) z - fullLocalGrad g i (x i)
  have centered (i : Fin N) : ∑ z, u i z = 0 := by
    have hn : (Fintype.card (D i) : ℝ) ≠ 0 := by positivity
    simp only [u, fullLocalGrad, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]
  simpa only [sampleVariance, sampleGrad, fullGlobalGrad, localVar, u, smul_sub,
      Finset.sum_sub_distrib] using sampleExpand p u centered

-- Each set of nonnegative local second moments is realizable in both models.
noncomputable def signed {N : ℕ} (m : Fin N → ℝ) (i : Fin N) (b : Bool) : Vec N :=
  EuclideanSpace.single i (if b then Real.sqrt (m i) else -Real.sqrt (m i))

theorem signedSq {N : ℕ} (m : Fin N → ℝ) (hm : ∀ i, 0 ≤ m i) (i : Fin N) (b : Bool) :
    ‖signed m i b‖^2 = m i := by
  rw [← real_inner_self_eq_norm_sq]
  cases b <;> simp [signed, EuclideanSpace.inner_single_left, Real.sq_sqrt (hm i)]

theorem signedOrth {N : ℕ} (m : Fin N → ℝ) (i j : Fin N) (h : i ≠ j) (b : Bool) :
    inner ℝ (signed m i b) (signed m j b) = 0 := by
  simp [signed, EuclideanSpace.inner_single_left, h, h.symm]

theorem signedPair {N : ℕ} (m : Fin N → ℝ) (i : Fin N) :
    signed m i true + signed m i false = 0 := by
  ext j
  by_cases e : j = i
  · subst j; simp [signed]
  · simp [signed, e, Ne.symm e]

theorem finiteRealization (h : Audit.A3908s6.claim_1)
    {N : ℕ} (hN : 0 < N) (p m σ : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, m i ≤ σ i ^ 2) :
    ∑ i, p i ^ 2 * m i ≤ ∑ i, p i ^ 2 * σ i ^ 2 := by
  let g : Fin N → Vec N → Bool → Vec N := fun i _ => signed m i
  have hc (i : Fin N) (x : Vec N) : fullLocalGrad g i x = 0 := by
    simp [fullLocalGrad, g, Fintype.sum_bool, signedPair]
  have hv (i : Fin N) (x : Vec N) : localVar g i x = m i := by
    unfold localVar
    simp only [hc, sub_zero, g, signedSq m hm, avgOverData, Fintype.sum_bool, Fintype.card_bool]
    push_cast
    ring
  have hd : ∀ i : Fin N, ∑ _ : Unit, (1 : ℝ) * localVar g i 0 ≤ σ i ^ 2 := by
    simpa [hv] using hb
  have e := h N N (fun _ => Bool) g p σ hN hp hp1 Unit (fun _ => 1) (by simp) (by simp)
    0 (fun _ _ _ => 0) hd
  simpa only [productExpand, hv, Fintype.sum_unique, one_mul] using e

theorem quadGradient {d : ℕ} (x : Vec d) :
    gradient (fun y : Vec d => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  ext y
  simp [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, two_mul]

theorem quadTaylor {d : ℕ} (x y : Vec d) :
    ‖y‖ ^ 2 = ‖x‖ ^ 2 + inner ℝ (gradient (fun z : Vec d => ‖z‖ ^ 2) x) (y - x) +
      2 / 2 * ‖y - x‖ ^ 2 := by
  rw [quadGradient, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm y x]
  ring

noncomputable def quad {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : Problem N N where
  p := p
  p_nonneg := hp
  p_sum := hp1
  F := fun _ x => ‖x‖ ^ 2
  L := 2
  mu := 2
  L_pos := by norm_num
  mu_pos := by norm_num
  differentiable := fun _ x => (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt
  smooth := fun _ x y => le_of_eq (quadTaylor x y)
  convex := fun _ x y => le_of_eq (quadTaylor x y).symm
  localMin := fun _ => 0
  local_minimal := by
    intro i x _
    simp [sq_nonneg]
  optimum := 0
  global_minimal := by
    intro x _
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

open scoped ENNReal
noncomputable def toss : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

theorem probToss : IsProbabilityMeasure toss := by
  constructor
  simp [toss, mul_add, ENNReal.inv_two_add_inv_two]

theorem signedMean {N : ℕ} (m : Fin N → ℝ) (i : Fin N) :
    (∫ b, signed m i b ∂toss) = 0 := by
  unfold toss
  rw [integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_dirac, integral_dirac, signedPair, smul_zero]

noncomputable def signedRun {N : ℕ} (m : Fin N → ℝ) : FedProcess Bool N N 0 where
  w := fun _ _ _ => 0
  g := fun _ => signed m
  eta := fun _ => 0
  E := 1
  E_pos := by decide
  indices := fun _ _ => Fin.elim0
  subsets := fun _ _ => ∅

theorem signedNoise {N : ℕ} (p m : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (t : ℕ) (i : Fin N) (b : Bool) :
    noise (quad p hp hp1) (signedRun m) t i b = signed m i b := by
  simp [noise, quad, signedRun, quadGradient]

theorem boolLp {N : ℕ} (g : Bool → Vec N) : MemLp g 2 toss := by
  letI := probToss
  refine MemLp.of_bound (measurable_of_countable g).aestronglyMeasurable
    (max ‖g true‖ ‖g false‖) (Filter.Eventually.of_forall fun b => ?_)
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

noncomputable def signedLaw {N : ℕ} (p m : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hm : ∀ i, 0 ≤ m i) :
    NoiseLaw (quad p hp hp1) (signedRun m) toss where
  history := fun _ => ⊥
  history_le := fun _ => bot_le
  increasing := monotone_const
  adapted := fun _ _ => stronglyMeasurable_const
  g_L2 := fun _ _ => boolLp _
  grad_L2 := fun _ _ => boolLp _
  w_L2 := fun _ _ => boolLp _
  unbiased := by
    intro t i
    letI := probToss
    rw [condExp_bot]
    simp [quad, signedRun, quadGradient, signedMean]
  orthogonal := by
    intro t i j hij
    simp only [signedNoise, signedOrth m i j hij, integral_zero]
  inner_integrable := by
    intro t i j
    letI := probToss
    simp only [signedNoise]
    by_cases e : i = j
    · subst j
      simp only [real_inner_self_eq_norm_sq, signedSq m hm]
      exact integrable_const _
    · simp only [signedOrth m i j e]
      exact integrable_const _

theorem processRealization (h : Audit.A3908.claim_6)
    {N : ℕ} (p m σ : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, m i ≤ σ i ^ 2) :
    ∑ i, p i ^ 2 * m i ≤ ∑ i, p i ^ 2 * σ i ^ 2 := by
  letI := probToss
  let law := signedLaw p m hp hp1 hm
  have hv (i : Fin N) :
      (∫ b, ‖noise (quad p hp hp1) (signedRun m) 0 i b‖ ^ 2 ∂toss) = m i := by
    simp only [signedNoise, signedSq m hm, integral_const, probReal_univ, one_smul]
  have e := h Bool toss N N 0 (quad p hp hp1) (signedRun m) law 0 σ (by
    intro i
    rw [hv]
    exact hb i)
  rw [processExpand toss _ _ law 0] at e
  simp only [hv] at e
  exact e

theorem solution : Audit.A3908.claim_6 ↔ Audit.A3908s6.claim_1 := by
  constructor
  · intro h N d D _ _ g p σ _ hp hp1 Ω _ q hq _ t w hb
    let m (i : Fin N) := ∑ ω, q ω * localVar g i (w t i ω)
    have hm (i : Fin N) : 0 ≤ m i := by
      apply Finset.sum_nonneg
      intro ω _
      refine mul_nonneg (hq ω) ?_
      unfold localVar avgOverData
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine le_of_eq_of_le ?_ (processRealization h p m σ hp hp1 hm hb)
    simp_rw [productExpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold m
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro h Ω _ prob _ d N K P R law t σ hb
    rw [processExpand prob P R law t]
    have hn : 0 < N := by
      by_contra! bad
      obtain rfl : N = 0 := Nat.eq_zero_of_le_zero bad
      have := P.p_sum
      simp at this
    exact finiteRealization h hn P.p (fun i => ∫ ω, ‖noise P R t i ω‖ ^ 2 ∂prob) σ
      P.p_nonneg P.p_sum (fun i => integral_nonneg fun ω => sq_nonneg _) hb

end Sub.S3908s6
