import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9140

open scoped BigOperators

-- Dispute-rescue resubmission for arXiv:1209.2385v1 (prior form A8324):
--   claim_1 : Theorem 4      (ContDiffOn ℝ 1 f (blockSet X), Armijo trial points ∈ blockSet X,
--                             Armijo uses dirDeriv f, printed Fig. 3 BSCA indices) [refuted]
--   claim_2 : Corollary 2(a) (sequential coordinatewise BSUM group updates over ϑ r,
--                             single-block u_i satisfying Assumption 2, quasiconvex in x_i,
--                             regularity via individual coordinate-block directions d_k^0) [refuted]

abbrev BlockSpace {n : ℕ} (m : Fin n → ℕ) :=
  PiLp 2 (fun i : Fin n => EuclideanSpace ℝ (Fin (m i)))

def blockSet {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))) : Set (BlockSpace m) :=
  {x | ∀ i, x i ∈ X i}

def blockUpdate {n : ℕ} {m : Fin n → ℕ} (y : BlockSpace m) (i : Fin n)
    (xi : EuclideanSpace ℝ (Fin (m i))) : BlockSpace m :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp y) i xi)

def blockDir {n : ℕ} {m : Fin n → ℕ} (i : Fin n)
    (di : EuclideanSpace ℝ (Fin (m i))) : BlockSpace m :=
  WithLp.toLp 2 (Pi.single i di)

noncomputable def dirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x d : E) : EReal :=
  Filter.liminf (fun t : ℝ => (((f (x + t • d) - f x) / t : ℝ) : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

def IsStationaryPt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (D : Set E) (x : E) : Prop :=
  x ∈ D ∧ ∀ d : E, x + d ∈ D → (0 : EReal) ≤ dirDeriv f x d

-- Regularity at z with respect to the updated blocks, using individual coordinate-block
-- directions d_k^0 = (0, ..., d_k, ..., 0) as defined in Section 2 of the paper.
def IsRegularWrtUpdatedBlocks {n : ℕ} {m : Fin n → ℕ}
    (f : BlockSpace m → ℝ)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (ϑ : ℕ → Finset (Fin n)) (z : BlockSpace m) : Prop :=
  z ∈ blockSet X ∧
  ∀ d : BlockSpace m, z + d ∈ blockSet X →
    (∀ r : ℕ, ∀ k ∈ ϑ r, (0 : EReal) ≤ dirDeriv f z (blockDir k (d k))) →
    (0 : EReal) ≤ dirDeriv f z d

def IsQuasiconvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 < θ → θ < 1 →
    f (θ • x + (1 - θ) • y) ≤ max (f x) (f y)

def IsCoordMin {n : ℕ} {m : Fin n → ℕ}
    (f : BlockSpace m → ℝ)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (z : BlockSpace m) : Prop :=
  z ∈ blockSet X ∧
  ∀ (k : Fin n) (dk : EuclideanSpace ℝ (Fin (m k))),
    z + blockDir k dk ∈ blockSet X → f z ≤ f (z + blockDir k dk)

def SatisfiesAssumpB {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ) : Prop :=
  (∀ i, ∀ y ∈ blockSet X, u i (y i) y = f y) ∧
  (∀ i, ∀ xi ∈ X i, ∀ y ∈ blockSet X, f (blockUpdate y i xi) ≤ u i xi y) ∧
  (∀ i, ∀ y ∈ blockSet X, ∀ di, y i + di ∈ X i →
    dirDeriv (fun xi => u i xi y) (y i) di = dirDeriv f y (blockDir i di)) ∧
  (∀ i, ContinuousOn (Function.uncurry (u i)) (X i ×ˢ blockSet X))

def IsOverlappingEssCyclic {n : ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n)) : Prop :=
  0 < T ∧
  (∀ r, (ϑ r).Nonempty) ∧
  (∀ r, (Finset.range T).biUnion (fun t => ϑ (r + t)) = Finset.univ)

-- Faithful encoding of Figure 3 BSCA pseudocode with the printed x^r indices in steps 5, 6, 7,
-- using the paper's directional derivative f'(x^r; d^r) and explicitly requiring every
-- Armijo trial point x^r + (αinit * β^j) • d^r (for j ≤ jr) to belong to blockSet X.
-- Note: 0-indexed step r computes x (r + 1) from x r, corresponding to printed r_paper = r + 1.
def IsBSCASeqPrinted {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (h : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (σ β αinit : ℝ) (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ,
    let i : Fin n := ⟨(r + 1) % n, Nat.mod_lt (r + 1) hn⟩
    ∃ (yi : EuclideanSpace ℝ (Fin (m i))) (yr : BlockSpace m) (jr : ℕ),
      yi ∈ X i ∧
      (∀ xi ∈ X i, h i yi (x r) ≤ h i xi (x r)) ∧
      yr i = yi ∧
      (∀ k : Fin n, k ≠ i → yr k = x (r + 1) k) ∧
      let d := yr - x (r + 1)
      let α := αinit * β ^ jr
      x (r + 1) + α • d ∈ blockSet X ∧
      (((-σ * α : ℝ) : EReal) * dirDeriv f (x (r + 1)) d) ≤
        ((f (x (r + 1)) - f (x (r + 1) + α • d) : ℝ) : EReal) ∧
      (∀ j < jr,
        x (r + 1) + (αinit * β ^ j) • d ∈ blockSet X ∧
        ((f (x (r + 1)) - f (x (r + 1) + (αinit * β ^ j) • d) : ℝ) : EReal) <
          (((-σ * (αinit * β ^ j) : ℝ) : EReal) * dirDeriv f (x (r + 1)) d)) ∧
      x (r + 1) = x r + α • (yr - x r) ∧
      x (r + 1) ∈ blockSet X

-- One outer iteration of sequential coordinatewise BSUM over a block group S ⊆ Fin n:
-- blocks of S are updated one by one in an ordering `order` (Nodup, order.toFinset = S),
-- each minimizing its single-block surrogate u_i(·, w s) against the latest iterate w s,
-- which guarantees successive decrease f(xNew) ≤ ... ≤ f(xOld) under Assumption B.
def IsBSUMGroupStep {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (S : Finset (Fin n)) (xOld xNew : BlockSpace m) : Prop :=
  ∃ (order : List (Fin n)) (w : ℕ → BlockSpace m),
    order.Nodup ∧
    order.toFinset = S ∧
    w 0 = xOld ∧
    w order.length = xNew ∧
    ∀ (s : ℕ) (hs : s < order.length),
      let i := order[s]
      w (s + 1) i ∈ X i ∧
      (∀ xi ∈ X i, u i (w (s + 1) i) (w s) ≤ u i xi (w s)) ∧
      (∀ k : Fin n, k ≠ i → w (s + 1) k = w s k)

def IsBSUMOverlapSeq {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (ϑ : ℕ → Finset (Fin n))
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ, IsBSUMGroupStep X u (ϑ r) (x r) (x (r + 1))

-- Claim 1: Theorem 4 (f continuously differentiable on the feasible product blockSet X,
-- Armijo trial points constrained to blockSet X, printed Fig. 3 BSCA indices)
def claim_1 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (h : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (σ β αinit : ℝ) (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    ContDiffOn ℝ 1 f (blockSet X) →
    (∀ i, ∀ y ∈ blockSet X, ∀ di, y i + di ∈ X i →
      dirDeriv (fun xi => h i xi y) (y i) di = dirDeriv f y (blockDir i di)) →
    (∀ i, ∀ y ∈ blockSet X, StrictConvexOn ℝ (X i) (fun xi => h i xi y)) →
    (∀ i, ContinuousOn (Function.uncurry (h i)) (X i ×ˢ blockSet X)) →
    0 < σ → σ < 1 → 0 < β → β < 1 → 0 < αinit →
    IsBSCASeqPrinted hn X f h σ β αinit x →
    ∀ z : BlockSpace m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsStationaryPt f (blockSet X) z

-- Claim 2: Corollary 2(a) (sequential coordinatewise BSUM over overlapping essentially cyclic
-- groups ϑ r, single-block u_i satisfying Assumption 2, quasiconvex in x_i, unique minimizers,
-- regularity defined using individual coordinate-block directions d_k^0)
def claim_2 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n))
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    IsOverlappingEssCyclic T ϑ →
    SatisfiesAssumpB X f u →
    (∀ i, ∀ y ∈ blockSet X, IsQuasiconvexOn (X i) (fun xi => u i xi y)) →
    (∀ r, ∀ i ∈ ϑ r, ∀ y ∈ blockSet X, ∃! xi, xi ∈ X i ∧ ∀ wi ∈ X i, u i xi y ≤ u i wi y) →
    IsBSUMOverlapSeq X ϑ u x →
    ∀ z : BlockSpace m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsCoordMin f X z ∧
        (IsRegularWrtUpdatedBlocks f X ϑ z → IsStationaryPt f (blockSet X) z)

-- ============================================================================
-- Helper lemmas
-- ============================================================================

private lemma blockUpdate_self {n : ℕ} {m : Fin n → ℕ} (y : BlockSpace m) (i : Fin n) :
    blockUpdate y i (y i) = y := by
  ext k j
  by_cases hki : k = i
  · subst hki; simp [blockUpdate]
  · simp [blockUpdate]

private lemma add_blockDir_eq_blockUpdate {n : ℕ} {m : Fin n → ℕ}
    (y : BlockSpace m) (i : Fin n) (di : EuclideanSpace ℝ (Fin (m i))) :
    y + blockDir i di = blockUpdate y i (y i + di) := by
  ext k j
  by_cases hki : k = i
  · subst hki; simp [blockDir, blockUpdate]
  · simp [blockDir, blockUpdate, hki]

private lemma smul_blockDir {n : ℕ} {m : Fin n → ℕ}
    (t : ℝ) (i : Fin n) (di : EuclideanSpace ℝ (Fin (m i))) :
    t • blockDir i di = blockDir i (t • di) := by
  ext k j
  by_cases hki : k = i
  · subst hki; simp [blockDir]
  · simp [blockDir, Pi.single_eq_of_ne hki]

private lemma dirDeriv_eq_of_tendsto {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {x d : E} {L : ℝ}
    (h : Filter.Tendsto (fun t : ℝ => (f (x + t • d) - f x) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    dirDeriv f x d = (L : EReal) := by
  have hcont : Continuous (fun r : ℝ => (r : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
  exact (hcont.continuousAt.tendsto.comp h).liminf_eq

private lemma tendsto_slope_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (d : E) :
    Filter.Tendsto (fun t : ℝ => (f (x + t • d) - f x) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f' d)) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa [id] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hf0 : HasFDerivAt f f' (x + (0 : ℝ) • d) := by simpa using hf
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • d)) (f' d) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hline
  have hslope := hcomp.tendsto_slope_zero_right
  refine hslope.congr fun t => ?_
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]

private lemma dirDeriv_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (d : E) :
    dirDeriv f x d = (f' d : EReal) :=
  dirDeriv_eq_of_tendsto (tendsto_slope_of_hasFDerivAt hf d)

private lemma dirDeriv_add_zero_deriv_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g q : E → ℝ} {y d : E}
    (hq : Filter.Tendsto (fun t : ℝ => (q (y + t • d) - q y) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    dirDeriv g y d ≤ dirDeriv (fun x => g x + q x) y d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r₁, hq_lt, hr1_lt⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨r₂, hr12, hr2_lt⟩ := EReal.exists_between_coe_real hr1_lt
  have hr12' : r₁ < r₂ := EReal.coe_lt_coe_iff.mp hr12
  have hε : 0 < r₂ - r₁ := sub_pos.mpr hr12'
  have hev_g : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (r₂ : EReal) < (((g (y + t • d) - g y) / t : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hr2_lt (by isBoundedDefault)
  have hev_q : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |(q (y + t • d) - q y) / t| < r₂ - r₁ := by
    have hball := hq.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
    filter_upwards [hball] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    exact ht
  have hle : (r₁ : EReal) ≤ dirDeriv (fun x => g x + q x) y d := by
    unfold dirDeriv
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_g, hev_q] with t hg hqt
    have hg' : r₂ < (g (y + t • d) - g y) / t := EReal.coe_lt_coe_iff.mp hg
    have hqt' : -(r₂ - r₁) < (q (y + t • d) - q y) / t := (abs_lt.mp hqt).1
    have hsum : r₁ ≤ ((g (y + t • d) + q (y + t • d)) - (g y + q y)) / t := by
      have hdiv : ((g (y + t • d) + q (y + t • d)) - (g y + q y)) / t =
          (g (y + t • d) - g y) / t + (q (y + t • d) - q y) / t := by ring
      linarith
    exact_mod_cast hsum
  exact not_lt_of_ge hle hq_lt

private lemma dirDeriv_add_zero_deriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g q : E → ℝ} {y d : E}
    (hq : Filter.Tendsto (fun t : ℝ => (q (y + t • d) - q y) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    dirDeriv (fun x => g x + q x) y d = dirDeriv g y d := by
  refine le_antisymm ?_ (dirDeriv_add_zero_deriv_le hq)
  have hneg : Filter.Tendsto (fun t : ℝ => ((-q (y + t • d)) - (-q y)) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := hq.neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    ring
  have hle := dirDeriv_add_zero_deriv_le (g := fun x => g x + q x) (q := fun x => -q x) hneg
  have heq : (fun x => g x + q x + -q x) = g := by ext x; ring
  rwa [heq] at hle

-- ============================================================================
-- Refutation of claim_1 (Theorem 4 — printed Fig. 3 BSCA indices)
-- ============================================================================

private abbrev Space1 := BlockSpace (fun _ : Fin 1 => 1)

private def mkS1 (t : ℝ) : Space1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => WithLp.toLp 2 (fun _ : Fin 1 => t))

private def bscaX : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ => {v | v 0 ∈ Set.Icc (-1 : ℝ) 1}

private noncomputable def bscaF (x : Space1) : ℝ :=
  (1 / 2 : ℝ) * (x 0 0) ^ 2

private noncomputable def bscaH (_ : Fin 1) (w : EuclideanSpace ℝ (Fin 1)) (y : Space1) : ℝ :=
  (1 / 4 : ℝ) * (w 0 - y 0 0) ^ 2 + (y 0 0) * (w 0 - y 0 0) + (1 / 2 : ℝ) * (y 0 0) ^ 2

private def bscaSeq (r : ℕ) : Space1 :=
  mkS1 ((-1 : ℝ) ^ r)

private lemma bscaF_hasFDerivAt (x : Space1) :
    HasFDerivAt bscaF
      ((x 0 0) • ((EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).comp
        (PiLp.proj 2 (fun _ : Fin 1 => EuclideanSpace ℝ (Fin 1)) 0))) x := by
  let L : Space1 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).comp
      (PiLp.proj 2 (fun _ : Fin 1 => EuclideanSpace ℝ (Fin 1)) 0)
  have hL : HasFDerivAt L L x := L.hasFDerivAt
  have hsq : HasFDerivAt (fun w : Space1 => (L w) ^ 2) ((2 * L x) • L) x := by
    have hmul := hL.mul hL
    have hmul' : HasFDerivAt (fun w : Space1 => (L w) ^ 2) (L x • L + L x • L) x := by
      simpa [Pi.mul_def, sq] using hmul
    convert hmul' using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
    ring
  have hhalf := hsq.const_mul (1 / 2 : ℝ)
  have heqf : (fun w : Space1 => (1 / 2 : ℝ) * (L w) ^ 2) = bscaF := rfl
  rw [heqf] at hhalf
  convert hhalf using 1
  ext v
  simp only [L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, smul_eq_mul]
  change x 0 0 * v 0 0 = 1 / 2 * (2 * x 0 0 * v 0 0)
  ring

theorem refute_claim_1 : ¬ claim_1 := by
  intro hclaim
  have hn : 0 < 1 := by norm_num
  have hclosed : ∀ i : Fin 1, IsClosed (bscaX i) := fun _ =>
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
  have hconv : ∀ i : Fin 1, Convex ℝ (bscaX i) := fun _ a ha b hb u v hu hv huv => by
    change u * a 0 + v * b 0 ∈ Set.Icc (-1 : ℝ) 1
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hf_cont : ContDiffOn ℝ 1 bscaF (blockSet bscaX) := by
    let L : Space1 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).comp
        (PiLp.proj 2 (fun _ : Fin 1 => EuclideanSpace ℝ (Fin 1)) 0)
    have hL : ContDiff ℝ 1 L := L.contDiff
    have heq : bscaF = fun w : Space1 => (1 / 2 : ℝ) * (L w) ^ 2 := rfl
    rw [heq]
    exact (contDiff_const.mul (hL.pow 2)).contDiffOn
  have h18 : ∀ i : Fin 1, ∀ y ∈ blockSet bscaX, ∀ di, y i + di ∈ bscaX i →
      dirDeriv (fun xi => bscaH i xi y) (y i) di = dirDeriv bscaF y (blockDir i di) := by
    intro i y _ di _
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hslope_h : Filter.Tendsto
        (fun t : ℝ => (bscaH 0 (y 0 + t • di) y - bscaH 0 (y 0) y) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (y 0 0 * di 0)) := by
      have h0 : Filter.Tendsto (fun t : ℝ => (1 / 4 : ℝ) * (di 0) ^ 2 * t + y 0 0 * di 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (y 0 0 * di 0)) := by
        have ht : Filter.Tendsto (fun t : ℝ => (1 / 4 : ℝ) * (di 0) ^ 2 * t + y 0 0 * di 0)
            (nhds (0 : ℝ)) (nhds ((1 / 4 : ℝ) * (di 0) ^ 2 * 0 + y 0 0 * di 0)) :=
          ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto
        rw [mul_zero, zero_add] at ht
        exact tendsto_nhdsWithin_of_tendsto_nhds ht
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hc : (y 0 + t • di) 0 = y 0 0 + t * di 0 := rfl
      dsimp only [bscaH]
      rw [hc]
      field_simp [ht.ne']
      ring
    have hdd_h : dirDeriv (fun xi => bscaH 0 xi y) (y 0) di = ((y 0 0 * di 0 : ℝ) : EReal) :=
      dirDeriv_eq_of_tendsto hslope_h
    have hdd_f : dirDeriv bscaF y (blockDir 0 di) = ((y 0 0 * di 0 : ℝ) : EReal) := by
      rw [dirDeriv_of_hasFDerivAt (bscaF_hasFDerivAt y) (blockDir 0 di)]
      exact congrArg (fun r : ℝ => (r : EReal)) (by simp [blockDir])
    rw [hdd_h, hdd_f]
  have hstrict : ∀ i : Fin 1, ∀ y ∈ blockSet bscaX,
      StrictConvexOn ℝ (bscaX i) (fun xi => bscaH i xi y) := by
    intro i y _
    refine ⟨hconv i, fun a _ b _ hab u v hu hv huv => ?_⟩
    have hne : a 0 ≠ b 0 := by
      intro heq
      apply hab
      ext j
      fin_cases j
      exact heq
    have hsq_pos : 0 < (a 0 - b 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    change bscaH i (u • a + v • b) y < u * bscaH i a y + v * bscaH i b y
    have hc : (u • a + v • b) 0 = u * a 0 + v * b 0 := rfl
    dsimp only [bscaH]
    rw [hc]
    have hid : (u * ((1 / 4 : ℝ) * (a 0 - y 0 0) ^ 2 + y 0 0 * (a 0 - y 0 0) + (1 / 2 : ℝ) * (y 0 0) ^ 2) +
          v * ((1 / 4 : ℝ) * (b 0 - y 0 0) ^ 2 + y 0 0 * (b 0 - y 0 0) + (1 / 2 : ℝ) * (y 0 0) ^ 2)) -
          ((1 / 4 : ℝ) * (u * a 0 + v * b 0 - y 0 0) ^ 2 + y 0 0 * (u * a 0 + v * b 0 - y 0 0) +
            (1 / 2 : ℝ) * (y 0 0) ^ 2) =
        (1 / 4 : ℝ) * u * v * (a 0 - b 0) ^ 2 := by
      have hv1 : v = 1 - u := by linarith
      rw [hv1]; ring
    have hpos : 0 < (1 / 4 : ℝ) * u * v * (a 0 - b 0) ^ 2 := by positivity
    linarith
  have hcont : ∀ i : Fin 1, ContinuousOn (Function.uncurry (bscaH i)) (bscaX i ×ˢ blockSet bscaX) := by
    intro i
    have hc : Continuous (Function.uncurry (bscaH i)) := by
      have heq : Function.uncurry (bscaH i) = fun p : EuclideanSpace ℝ (Fin 1) × Space1 =>
          (1 / 4 : ℝ) * (p.1 0 - p.2 0 0) ^ 2 + p.2 0 0 * (p.1 0 - p.2 0 0) +
          (1 / 2 : ℝ) * (p.2 0 0) ^ 2 := rfl
      rw [heq]
      have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Space1 => p.1 0) :=
        (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Space1 => p.2 0 0) :=
        (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
      fun_prop
    exact hc.continuousOn
  have hx_mem : ∀ r : ℕ, bscaSeq r ∈ blockSet bscaX := by
    intro r i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (-1 : ℝ) ^ r ∈ Set.Icc (-1 : ℝ) 1
    rw [Set.mem_Icc, ← abs_le, abs_pow, abs_neg, abs_one, one_pow]
  have hBSCA : IsBSCASeqPrinted hn bscaX bscaF bscaH (1 / 2) (1 / 2) 1 bscaSeq := by
    refine ⟨hx_mem 0, fun r => ?_⟩
    let i0 : Fin 1 := ⟨(r + 1) % 1, Nat.mod_lt (r + 1) hn⟩
    refine ⟨bscaSeq (r + 1) i0, bscaSeq (r + 1), 0, hx_mem (r + 1) i0, ?_, rfl, ?_, ?_, ?_, ?_, ?_, hx_mem (r + 1)⟩
    · intro xi _
      have hi0 : i0 = 0 := Subsingleton.elim i0 0
      rw [hi0]
      dsimp only [bscaH]
      have h1 : bscaSeq r 0 0 = (-1 : ℝ) ^ r := rfl
      have h2 : bscaSeq (r + 1) 0 0 = -((-1 : ℝ) ^ r) := by
        change (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r)
        rw [pow_succ]; ring
      rw [h1, h2]
      have hnn : 0 ≤ (1 / 4 : ℝ) * (xi 0 + (-1 : ℝ) ^ r) ^ 2 := by positivity
      linarith
    · intro k hk
      exact absurd (Subsingleton.elim k i0) hk
    · simpa only [sub_self, smul_zero, add_zero] using hx_mem (r + 1)
    · have hdd0 : dirDeriv bscaF (bscaSeq (r + 1)) 0 = (0 : EReal) := by
        rw [dirDeriv_of_hasFDerivAt (bscaF_hasFDerivAt (bscaSeq (r + 1))) 0]
        simp
      simp only [sub_self, smul_zero, add_zero, hdd0, mul_zero, EReal.coe_zero, le_refl]
    · intro j hj; omega
    · simp only [pow_zero, mul_one, one_smul, add_sub_cancel]
  let z : Space1 := mkS1 1
  let φ : ℕ → ℕ := fun k => 2 * k
  have hφ_mono : StrictMono φ := fun a b hab => by dsimp only [φ]; omega
  have hconst : bscaSeq ∘ φ = fun _ => z := by
    funext k
    change mkS1 ((-1 : ℝ) ^ (2 * k)) = mkS1 1
    rw [pow_mul, neg_one_sq, one_pow]
  have hlim : Filter.Tendsto (bscaSeq ∘ φ) Filter.atTop (nhds z) := by
    rw [hconst]; exact tendsto_const_nhds
  have hstat := hclaim hn bscaX bscaF bscaH (1 / 2) (1 / 2) 1 bscaSeq
    hclosed hconv hf_cont h18 hstrict hcont
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hBSCA z ⟨φ, hφ_mono, hlim⟩
  let dneg : Space1 := mkS1 (-1)
  have hfeas : z + dneg ∈ blockSet bscaX := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (1 + -1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
    norm_num
  have hge := hstat.2 dneg hfeas
  have hdd : dirDeriv bscaF z dneg = ((-1 : ℝ) : EReal) := by
    have h := dirDeriv_of_hasFDerivAt (bscaF_hasFDerivAt z) dneg
    rw [h]
    congr 1
    change (1 : ℝ) * (-1 : ℝ) = -1
    ring
  rw [hdd] at hge
  have hle : (0 : ℝ) ≤ -1 := EReal.coe_le_coe_iff.mp hge
  norm_num at hle

-- ============================================================================
-- Refutation of claim_2 (Corollary 2(a) — sequential coordinatewise BSUM
-- over overlapping essentially cyclic groups ϑ r, individual d_k^0 regularity)
-- ============================================================================

private abbrev Box2Sp := BlockSpace (fun _ : Fin 2 => 1)

private def box2X : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ => {v | v 0 ∈ Set.Icc (-1 : ℝ) 1}

private lemma box2X_closed : ∀ i : Fin 2, IsClosed (box2X i) := fun _ =>
  isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)

private lemma box2X_convex : ∀ i : Fin 2, Convex ℝ (box2X i) := fun _ a ha b hb u v hu hv huv => by
  change u * a 0 + v * b 0 ∈ Set.Icc (-1 : ℝ) 1
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

private lemma box2_zero_mem : (0 : Box2Sp) ∈ blockSet box2X := fun _ => by
  change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num

private def ce1_f (x : Box2Sp) : ℝ := -((x 0 0) ^ 2 + (x 1 0) ^ 2)

private def ce1_u (i : Fin 2) (xi : EuclideanSpace ℝ (Fin 1)) (y : Box2Sp) : ℝ :=
  ce1_f (blockUpdate y i xi) + 2 * (xi 0 - y i 0) ^ 2

private lemma ce1_u_formula (i : Fin 2) (xi : EuclideanSpace ℝ (Fin 1)) (y : Box2Sp) :
    ce1_u i xi y = (xi 0) ^ 2 - 4 * (y i 0) * (xi 0) + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2 := by
  fin_cases i
  · change -((xi 0) ^ 2 + (y 1 0) ^ 2) + 2 * (xi 0 - y 0 0) ^ 2 =
      (xi 0) ^ 2 - 4 * (y 0 0) * (xi 0) + 2 * (y 0 0) ^ 2 - (y 1 0) ^ 2
    ring
  · change -((y 0 0) ^ 2 + (xi 0) ^ 2) + 2 * (xi 0 - y 1 0) ^ 2 =
      (xi 0) ^ 2 - 4 * (y 1 0) * (xi 0) + 2 * (y 1 0) ^ 2 - (y 0 0) ^ 2
    ring

private lemma ce1_quad_unique_min (a : ℝ) :
    ∃! t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, t ^ 2 - 4 * a * t ≤ s ^ 2 - 4 * a * s := by
  let t0 : ℝ := max (-1 : ℝ) (min (1 : ℝ) (2 * a))
  refine ⟨t0, ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩, ?_⟩
  · intro s hs
    have hprod : 0 ≤ (t0 - 2 * a) * (s - t0) := by
      dsimp only [t0]
      by_cases h1 : 2 * a ≤ -1
      · have heq : max (-1 : ℝ) (min (1 : ℝ) (2 * a)) = -1 := by
          rw [min_eq_right (by linarith), max_eq_left h1]
        rw [heq]; nlinarith [hs.1]
      · by_cases h2 : 1 ≤ 2 * a
        · have heq : max (-1 : ℝ) (min (1 : ℝ) (2 * a)) = 1 := by
            rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [heq]; nlinarith [hs.2]
        · have heq : max (-1 : ℝ) (min (1 : ℝ) (2 * a)) = 2 * a := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [heq]; simp
    nlinarith [sq_nonneg (s - t0)]
  · intro t ⟨ht, hmin⟩
    have hle := hmin t0 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hprod : 0 ≤ (t0 - 2 * a) * (t - t0) := by
      dsimp only [t0]
      by_cases h1 : 2 * a ≤ -1
      · have heq : max (-1 : ℝ) (min (1 : ℝ) (2 * a)) = -1 := by
          rw [min_eq_right (by linarith), max_eq_left h1]
        rw [heq]; nlinarith [ht.1]
      · by_cases h2 : 1 ≤ 2 * a
        · have heq : max (-1 : ℝ) (min (1 : ℝ) (2 * a)) = 1 := by
            rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [heq]; nlinarith [ht.2]
        · have heq : max (-1 : ℝ) (min (1 : ℝ) (2 * a)) = 2 * a := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [heq]; simp
    have hsq : (t - t0) ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (t - t0)]

private lemma ce1_assumpB : SatisfiesAssumpB box2X ce1_f ce1_u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i y _; simp [ce1_u, blockUpdate_self]
  · intro i xi _ y _; dsimp only [ce1_u]; linarith [sq_nonneg (xi 0 - y i 0)]
  · intro i y _ di _
    have hq : Filter.Tendsto
        (fun t : ℝ => (2 * ((y i + t • di) 0 - y i 0) ^ 2 - 2 * (y i 0 - y i 0) ^ 2) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ => 2 * (di 0) ^ 2 * t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
          ((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul (2 * (di 0) ^ 2))
        rwa [mul_zero] at h
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hcoord : (y i + t • di) 0 = y i 0 + t * di 0 := rfl
      rw [hcoord]
      field_simp [ht.ne']
      ring
    have heq := dirDeriv_add_zero_deriv (g := fun xi => ce1_f (blockUpdate y i xi))
      (q := fun xi => 2 * (xi 0 - y i 0) ^ 2) hq
    rw [show (fun xi => ce1_u i xi y) = (fun xi => ce1_f (blockUpdate y i xi) +
        2 * (xi 0 - y i 0) ^ 2) from rfl, heq]
    unfold dirDeriv
    congr 1
    funext t
    dsimp only
    have h1 : blockUpdate y i (y i + t • di) = y + t • blockDir (m := fun _ : Fin 2 => 1) i di := by
      rw [← add_blockDir_eq_blockUpdate, smul_blockDir]
    rw [blockUpdate_self y i, h1]
  · intro i
    have hcont : Continuous (Function.uncurry (ce1_u i)) := by
      have heq : Function.uncurry (ce1_u i) = fun p =>
          (p.1 0) ^ 2 - 4 * (p.2 i 0) * (p.1 0) + 2 * (p.2 i 0) ^ 2 - (p.2 (1 - i) 0) ^ 2 := by
        ext p; exact ce1_u_formula i p.1 p.2
      rw [heq]
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Sp => p.1 0) :=
        (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Sp => p.2 i 0) :=
        (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
      have hc3 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Sp => p.2 (1 - i) 0) :=
        (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ (1 - i)).comp continuous_snd)
      fun_prop
    exact hcont.continuousOn

private lemma ce1_quasiconvex (i : Fin 2) (y : Box2Sp) :
    IsQuasiconvexOn (box2X i) (fun xi => ce1_u i xi y) := by
  intro a _ b _ θ hθ0 hθ1
  dsimp only
  rw [ce1_u_formula, ce1_u_formula, ce1_u_formula]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hconv : (θ * a 0 + (1 - θ) * b 0) ^ 2 - 4 * y i 0 * (θ * a 0 + (1 - θ) * b 0) ≤
      θ * ((a 0) ^ 2 - 4 * y i 0 * a 0) + (1 - θ) * ((b 0) ^ 2 - 4 * y i 0 * b 0) := by
    have : θ * ((a 0) ^ 2 - 4 * y i 0 * a 0) + (1 - θ) * ((b 0) ^ 2 - 4 * y i 0 * b 0) -
        ((θ * a 0 + (1 - θ) * b 0) ^ 2 - 4 * y i 0 * (θ * a 0 + (1 - θ) * b 0)) =
        θ * (1 - θ) * (a 0 - b 0) ^ 2 := by ring
    have hnn : 0 ≤ θ * (1 - θ) * (a 0 - b 0) ^ 2 :=
      mul_nonneg (mul_nonneg hθ0.le (by linarith)) (sq_nonneg _)
    linarith
  have hmax : θ * ((a 0) ^ 2 - 4 * y i 0 * a 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2) +
      (1 - θ) * ((b 0) ^ 2 - 4 * y i 0 * b 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2) ≤
      max ((a 0) ^ 2 - 4 * y i 0 * a 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2)
        ((b 0) ^ 2 - 4 * y i 0 * b 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2) := by
    rcases le_total
      ((a 0) ^ 2 - 4 * y i 0 * a 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2)
      ((b 0) ^ 2 - 4 * y i 0 * b 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  linarith

private lemma ce1_unique (i : Fin 2) (y : Box2Sp) :
    ∃! xi, xi ∈ box2X i ∧ ∀ wi ∈ box2X i, ce1_u i xi y ≤ ce1_u i wi y := by
  obtain ⟨t0, ⟨ht0_mem, ht0_min⟩, ht0_uniq⟩ := ce1_quad_unique_min (y i 0)
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => t0)
  refine ⟨x0, ⟨ht0_mem, fun wi hwi => ?_⟩, fun wi ⟨hwi_mem, hwi_min⟩ => ?_⟩
  · rw [ce1_u_formula, ce1_u_formula]
    have hx0 : x0 0 = t0 := rfl
    rw [hx0]
    linarith [ht0_min (wi 0) hwi]
  · have hwi0 : wi 0 = t0 := ht0_uniq (wi 0) ⟨hwi_mem, fun s hs => by
      let ws : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => s)
      have h := hwi_min ws hs
      rw [ce1_u_formula, ce1_u_formula] at h
      have hws : ws 0 = s := rfl
      rw [hws] at h
      linarith⟩
    ext j
    fin_cases j
    exact hwi0

-- Genuinely overlapping essentially cyclic schedule of period T = 2:
-- even iterations update {0, 1} sequentially; odd iterations update {1}.
private def overlap2 (r : ℕ) : Finset (Fin 2) :=
  if r % 2 = 0 then Finset.univ else {1}

private lemma overlap2_oec : IsOverlappingEssCyclic 2 overlap2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro r
    unfold overlap2
    split_ifs
    · exact ⟨0, Finset.mem_univ 0⟩
    · exact Finset.singleton_nonempty 1
  · intro r
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
    by_cases h : r % 2 = 0
    · exact ⟨0, by norm_num, by simp [overlap2, h]⟩
    · refine ⟨1, by norm_num, ?_⟩
      have h1 : (r + 1) % 2 = 0 := by omega
      simp [overlap2, h1]

theorem refute_claim_2 : ¬ claim_2 := by
  intro hclaim
  have hBSUM : IsBSUMOverlapSeq box2X overlap2 ce1_u (fun _ => (0 : Box2Sp)) := by
    refine ⟨box2_zero_mem, fun r => ?_⟩
    refine ⟨(overlap2 r).toList, (fun _ => (0 : Box2Sp)),
      Finset.nodup_toList _, Finset.toList_toFinset _, rfl, rfl, fun s _ => ?_⟩
    refine ⟨box2_zero_mem _, fun xi _ => ?_, fun _ _ => rfl⟩
    rw [ce1_u_formula, ce1_u_formula]
    have hz : ∀ k : Fin 2, (0 : Box2Sp) k 0 = 0 := fun _ => rfl
    simp [hz]
    exact sq_nonneg _
  have hres := hclaim 2 overlap2 box2X ce1_f ce1_u (fun _ => 0)
    box2X_closed box2X_convex overlap2_oec ce1_assumpB
    (fun i y _ => ce1_quasiconvex i y)
    (fun _ i _ y _ => ce1_unique i y)
    hBSUM 0 ⟨id, strictMono_id, tendsto_const_nhds⟩
  have ⟨_, hmin⟩ := hres.1
  let d0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hmem : (0 : Box2Sp) + blockDir 0 d0 ∈ blockSet box2X := fun k => by
    fin_cases k
    · change (0 + 1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
    · change (0 + 0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
  have hle := hmin 0 d0 hmem
  have h0 : ce1_f 0 = 0 := by simp [ce1_f]
  have h1 : ce1_f ((0 : Box2Sp) + blockDir 0 d0) = -1 := by
    simp [ce1_f, blockDir, d0]
  linarith

end Audit.A9140
