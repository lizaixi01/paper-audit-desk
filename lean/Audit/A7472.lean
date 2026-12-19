import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7472

open scoped BigOperators

-- Partial resubmission for arXiv:1209.2385v1 (A6793):
--   claim_1 : Proposition 1  (fixed liminf directional derivative for f1)        [proved]
--   claim_2 : Proposition 2  (verbatim without unprinted C^1 on u_{0,i})         [refuted]
--   claim_3 : Corollary 2(b) (updated-block Assump B, iterate uniqueness, reg.)  [refuted]
--   claim_4 : Corollary 3    (verbatim without unprinted continuity, Fig. 3 idx) [refuted]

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

def blockSlice {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (y : BlockSpace m) (S : Finset (Fin n)) : Set (BlockSpace m) :=
  {x | x ∈ blockSet X ∧ ∀ k, k ∉ S → x k = y k}

def blockProj {n : ℕ} {m : Fin n → ℕ} (S : Finset (Fin n))
    (d : BlockSpace m) : BlockSpace m :=
  WithLp.toLp 2 (fun k => if k ∈ S then d k else 0)

noncomputable def dirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x d : E) : EReal :=
  Filter.liminf (fun t : ℝ => (((f (x + t • d) - f x) / t : ℝ) : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

def IsStationaryPt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (D : Set E) (x : E) : Prop :=
  x ∈ D ∧ ∀ d : E, x + d ∈ D → (0 : EReal) ≤ dirDeriv f x d

def IsRegularWrtBlocks {n : ℕ} {m : Fin n → ℕ}
    (f : BlockSpace m → ℝ)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (B : Set (Finset (Fin n))) (z : BlockSpace m) : Prop :=
  z ∈ blockSet X ∧
  ∀ d : BlockSpace m, z + d ∈ blockSet X →
    (∀ S ∈ B, (0 : EReal) ≤ dirDeriv f z (blockProj S d)) →
    (0 : EReal) ≤ dirDeriv f z d

def IsOverlappingEssCyclic {n : ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n)) : Prop :=
  0 < T ∧
  (∀ r, (ϑ r).Nonempty) ∧
  (∀ r, (Finset.range T).biUnion (fun t => ϑ (r + t)) = Finset.univ)

def SatisfiesAssumpBForBlocks {n : ℕ} {m : Fin n → ℕ}
    (ϑ : ℕ → Finset (Fin n))
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ) : Prop :=
  (∀ r, ∀ y ∈ blockSet X, u (ϑ r) y y = f y) ∧
  (∀ r, ∀ y ∈ blockSet X, ∀ x ∈ blockSlice X y (ϑ r), f x ≤ u (ϑ r) x y) ∧
  (∀ r, ∀ y ∈ blockSet X, ∀ d, y + d ∈ blockSlice X y (ϑ r) →
    dirDeriv (fun x => u (ϑ r) x y) y d = dirDeriv f y d) ∧
  (∀ r, ContinuousOn (Function.uncurry (u (ϑ r))) (blockSet X ×ˢ blockSet X))

def IsBSUMOverlapSeq {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (ϑ : ℕ → Finset (Fin n))
    (u : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ,
    x (r + 1) ∈ blockSlice X (x r) (ϑ r) ∧
    ∀ w ∈ blockSlice X (x r) (ϑ r), u (ϑ r) (x (r + 1)) (x r) ≤ u (ϑ r) w (x r)

def IsBSCAOverlapSeqPrinted {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (ϑ : ℕ → Finset (Fin n))
    (f : BlockSpace m → ℝ)
    (h : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (σ β αinit : ℝ) (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ,
    ∃ (yr ysub : BlockSpace m) (jr : ℕ),
      ysub ∈ blockSlice X (x r) (ϑ r) ∧
      (∀ w ∈ blockSlice X (x r) (ϑ r), h (ϑ r) ysub (x r) ≤ h (ϑ r) w (x r)) ∧
      (∀ k ∈ ϑ r, yr k = ysub k) ∧
      (∀ k, k ∉ ϑ r → yr k = x (r + 1) k) ∧
      let d := yr - x (r + 1)
      let α := αinit * β ^ jr
      f (x (r + 1)) - f (x (r + 1) + α • d) ≥ -σ * α * fderiv ℝ f (x (r + 1)) d ∧
      (∀ j < jr, f (x (r + 1)) - f (x (r + 1) + (αinit * β ^ j) • d) <
        -σ * (αinit * β ^ j) * fderiv ℝ f (x (r + 1)) d) ∧
      x (r + 1) = x r + α • (yr - x r) ∧
      x (r + 1) ∈ blockSet X

-- Claim 1: Proposition 1 (faithful liminf directional derivative condition for f1)
def claim_1 : Prop :=
  ∀ {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ f₁ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ),
    IsClosed X → Convex ℝ X →
    ContDiff ℝ 1 f₀ →
    ContDiff ℝ 1 (Function.uncurry u₀) →
    (∀ x ∈ X, ∀ d, x + d ∈ X → ∃ L : ℝ, dirDeriv f₁ x d = (L : EReal)) →
    (∀ y ∈ X, u₀ y y = f₀ y) →
    (∀ x ∈ X, ∀ y ∈ X, f₀ x ≤ u₀ x y) →
    let f := fun x => f₀ x + f₁ x
    let u := fun x y => u₀ x y + f₁ x
    (∀ y ∈ X, u y y = f y) ∧
    (∀ x ∈ X, ∀ y ∈ X, f x ≤ u x y) ∧
    (∀ y ∈ X, ∀ d, y + d ∈ X → dirDeriv (fun x => u x y) y d = dirDeriv f y d)

-- Claim 2: Proposition 2 (verbatim printed statement omitting C^1 on u_{0,i})
def claim_2 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f₀ f₁ : BlockSpace m → ℝ)
    (u₀ : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    ContDiff ℝ 1 f₀ →
    (∀ x ∈ blockSet X, ∀ d : BlockSpace m, x + d ∈ blockSet X →
      ∃ L : ℝ, dirDeriv f₁ x d = (L : EReal)) →
    (∀ i, ∀ y ∈ blockSet X, u₀ i (y i) y = f₀ y) →
    (∀ i, ∀ xi ∈ X i, ∀ y ∈ blockSet X, f₀ (blockUpdate y i xi) ≤ u₀ i xi y) →
    let f := fun x => f₀ x + f₁ x
    let u := fun i xi y => u₀ i xi y + f₁ (blockUpdate y i xi)
    (∀ i, ∀ y ∈ blockSet X, u i (y i) y = f y) ∧
    (∀ i, ∀ xi ∈ X i, ∀ y ∈ blockSet X, f (blockUpdate y i xi) ≤ u i xi y) ∧
    (∀ i, ∀ y ∈ blockSet X, ∀ di, y i + di ∈ X i →
      dirDeriv (fun xi => u i xi y) (y i) di = dirDeriv f y (blockDir i di))

-- Claim 3: Corollary 2(b) (faithful updated-block Assump B, iterate uniqueness, updated-block regularity)
def claim_3 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n))
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    IsOverlappingEssCyclic T ϑ →
    SatisfiesAssumpBForBlocks ϑ X f u →
    IsBSUMOverlapSeq X ϑ u x →
    IsCompact {w ∈ blockSet X | f w ≤ f (x 0)} →
    (∀ r, ∃! w, w ∈ blockSlice X (x r) (ϑ r) ∧
      ∀ v ∈ blockSlice X (x r) (ϑ r), u (ϑ r) w (x r) ≤ u (ϑ r) v (x r)) →
    (∀ z, IsStationaryPt f (blockSet X) z → IsRegularWrtBlocks f X (Set.range ϑ) z) →
    Filter.Tendsto (fun r => Metric.infDist (x r) {z | IsStationaryPt f (blockSet X) z})
      Filter.atTop (nhds 0)

-- Claim 4: Corollary 3 (verbatim printed statement omitting continuity of h, with Fig. 3 BSCA indices)
def claim_4 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n))
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (h : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (σ β αinit : ℝ) (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    IsOverlappingEssCyclic T ϑ →
    ContDiff ℝ 1 f →
    (∀ r, ∀ y ∈ blockSet X, ∀ d, y + d ∈ blockSlice X y (ϑ r) →
      dirDeriv (fun w => h (ϑ r) w y) y d = dirDeriv f y d) →
    (∀ r, ∀ y ∈ blockSet X, StrictConvexOn ℝ (blockSlice X y (ϑ r)) (fun w => h (ϑ r) w y)) →
    0 < σ → σ < 1 → 0 < β → β < 1 → 0 < αinit →
    IsBSCAOverlapSeqPrinted X ϑ f h σ β αinit x →
    ∀ z : BlockSpace m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsStationaryPt f (blockSet X) z


private lemma blockUpdate_apply_self {n : ℕ} {m : Fin n → ℕ}
    (y : BlockSpace m) (i : Fin n) (xi : EuclideanSpace ℝ (Fin (m i))) :
    blockUpdate y i xi i = xi := by
  simp [blockUpdate]

private lemma blockUpdate_apply_ne {n : ℕ} {m : Fin n → ℕ}
    (y : BlockSpace m) {i k : Fin n} (hki : k ≠ i) (xi : EuclideanSpace ℝ (Fin (m i))) :
    blockUpdate y i xi k = y k := by
  simp [blockUpdate, hki]

private lemma blockUpdate_self {n : ℕ} {m : Fin n → ℕ} (y : BlockSpace m) (i : Fin n) :
    blockUpdate y i (y i) = y := by
  ext k j
  by_cases hki : k = i
  · subst hki; simp [blockUpdate]
  · simp [blockUpdate]

private lemma blockDir_apply_self {n : ℕ} {m : Fin n → ℕ}
    (i : Fin n) (di : EuclideanSpace ℝ (Fin (m i))) :
    blockDir i di i = di := by
  simp [blockDir]

private lemma blockDir_apply_ne {n : ℕ} {m : Fin n → ℕ}
    {i k : Fin n} (hki : k ≠ i) (di : EuclideanSpace ℝ (Fin (m i))) :
    blockDir i di k = 0 := by
  simp [blockDir, Pi.single_eq_of_ne hki]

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

private lemma sum_blockDir {n : ℕ} {m : Fin n → ℕ} (d : BlockSpace m) :
    ∑ i : Fin n, blockDir i (d i) = d := by
  ext k j
  have h1 : ∀ s : Finset (Fin n), (∑ i ∈ s, blockDir i (d i)) k = ∑ i ∈ s, blockDir i (d i) k := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  rw [h1 Finset.univ, Finset.sum_eq_single k]
  · simp [blockDir]
  · intro i _ hik; simp [blockDir, Pi.single_eq_of_ne (Ne.symm hik)]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma isClosed_blockSet {n : ℕ} {m : Fin n → ℕ}
    {X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))}
    (hX : ∀ i, IsClosed (X i)) : IsClosed (blockSet X) := by
  have heq : blockSet X = ⋂ i : Fin n, (fun x : BlockSpace m => x i) ⁻¹' X i := by
    ext x; simp [blockSet]
  rw [heq]
  exact isClosed_iInter fun i => (hX i).preimage (PiLp.continuous_apply 2 _ i)

private lemma convex_blockSet {n : ℕ} {m : Fin n → ℕ}
    {X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))}
    (hX : ∀ i, Convex ℝ (X i)) : Convex ℝ (blockSet X) := by
  intro x hx y hy a b ha hb hab i
  exact hX i (hx i) (hy i) ha hb hab

private lemma isClosed_blockSlice {n : ℕ} {m : Fin n → ℕ}
    {X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))}
    (hX : ∀ i, IsClosed (X i)) (y : BlockSpace m) (S : Finset (Fin n)) :
    IsClosed (blockSlice X y S) := by
  have heq : blockSlice X y S =
      blockSet X ∩ ⋂ (k : Fin n) (_ : k ∉ S), {x : BlockSpace m | x k = y k} := by
    ext x; simp [blockSlice]
  rw [heq]
  refine (isClosed_blockSet hX).inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_)
  exact isClosed_eq (PiLp.continuous_apply 2 _ k) continuous_const

private lemma convex_blockSlice {n : ℕ} {m : Fin n → ℕ}
    {X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))}
    (hX : ∀ i, Convex ℝ (X i)) (y : BlockSpace m) (S : Finset (Fin n)) :
    Convex ℝ (blockSlice X y S) := by
  intro x hx w hw a b ha hb hab
  refine ⟨convex_blockSet hX hx.1 hw.1 ha hb hab, fun k hk => ?_⟩
  change a • x k + b • w k = y k
  rw [hx.2 k hk, hw.2 k hk, ← add_smul, hab, one_smul]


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

private lemma dirDeriv_nonneg_of_min {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hconv : Convex ℝ D) {f : E → ℝ} {x d : E}
    (hx : x ∈ D) (hxd : x + d ∈ D) (hmin : ∀ w ∈ D, f x ≤ f w) :
    (0 : EReal) ≤ dirDeriv f x d := by
  unfold dirDeriv
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have hmem : x + t • d ∈ D := by
    have heq : x + t • d = (1 - t) • x + t • (x + d) := by
      rw [smul_add, sub_smul, one_smul]; abel
    rw [heq]
    exact hconv hx hxd (by linarith [ht.2]) ht.1.le (by ring)
  have hnonneg : 0 ≤ (f (x + t • d) - f x) / t :=
    div_nonneg (sub_nonneg.mpr (hmin _ hmem)) ht.1.le
  exact_mod_cast hnonneg


private lemma fderiv_eq_of_tight_upper_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hconv : Convex ℝ D)
    {f₀ : E → ℝ} {u₀ : E → E → ℝ}
    (hf₀ : ContDiff ℝ 1 f₀) (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀))
    (htight : ∀ y ∈ D, u₀ y y = f₀ y)
    (hub : ∀ x ∈ D, ∀ y ∈ D, f₀ x ≤ u₀ x y)
    {y d : E} (hy : y ∈ D) (hyd : y + d ∈ D) :
    fderiv ℝ (fun x => u₀ x y) y d = fderiv ℝ f₀ y d := by
  have hu_at : ∀ z : E, HasFDerivAt (fun x => u₀ x z)
      ((fderiv ℝ (Function.uncurry u₀) (z, z)).comp (ContinuousLinearMap.inl ℝ E E)) z := by
    intro z
    have hdiff := (hu₀.differentiable (by simp) (z, z)).hasFDerivAt
    have hinl : HasFDerivAt (fun x : E => (x, z)) (ContinuousLinearMap.inl ℝ E E) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const z z)
    exact hdiff.comp (f := fun x : E => (x, z)) z hinl
  have hmid : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0) =
        fderiv ℝ f₀ (y + α • d) d := by
    intro α hα
    set z := y + α • d
    have hzD : z ∈ D := by
      have heq : z = (1 - α) • y + α • (y + d) := by
        dsimp only [z]; rw [smul_add, sub_smul, one_smul]; abel
      rw [heq]; exact hconv hy hyd (by linarith [hα.2]) hα.1.le (by ring)
    have hfu := hu_at z
    have hff := (hf₀.differentiable (by simp) z).hasFDerivAt
    have hge : fderiv ℝ f₀ z d ≤ fderiv ℝ (Function.uncurry u₀) (z, z) (d, 0) := by
      have h1 := tendsto_slope_of_hasFDerivAt hff d
      have h2 := tendsto_slope_of_hasFDerivAt hfu d
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hα.2)] with t ht
      have hztD : z + t • d ∈ D := by
        have heq : z + t • d = (1 - (α + t)) • y + (α + t) • (y + d) := by
          dsimp only [z]; rw [smul_add, sub_smul, one_smul, add_smul, add_smul]; abel
        rw [heq]
        exact hconv hy hyd (by linarith [ht.2]) (by linarith [hα.1, ht.1]) (by ring)
      have hle := hub (z + t • d) hztD z hzD
      rw [htight z hzD]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hle _) ht.1.le
    have hle : fderiv ℝ (Function.uncurry u₀) (z, z) (d, 0) ≤ fderiv ℝ f₀ z d := by
      have h1 := tendsto_slope_of_hasFDerivAt hff (-d)
      have h2 := tendsto_slope_of_hasFDerivAt hfu (-d)
      have hneg : fderiv ℝ f₀ z (-d) ≤ fderiv ℝ (Function.uncurry u₀) (z, z) (-d, 0) := by
        refine le_of_tendsto_of_tendsto h1 h2 ?_
        filter_upwards [Ioo_mem_nhdsGT hα.1] with t ht
        have hztD : z + t • (-d) ∈ D := by
          have heq : z + t • (-d) = (1 - (α - t)) • y + (α - t) • (y + d) := by
            dsimp only [z]; rw [smul_add, sub_smul, one_smul, sub_smul, smul_neg, sub_smul]; abel
          rw [heq]
          exact hconv hy hyd (by linarith [hα.2, ht.1]) (by linarith [ht.2]) (by ring)
        have hle' := hub (z + t • (-d)) hztD z hzD
        rw [htight z hzD]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hle' _) ht.1.le
      have hm1 : fderiv ℝ f₀ z (-d) = -fderiv ℝ f₀ z d := map_neg _ _
      have hm2 : fderiv ℝ (Function.uncurry u₀) (z, z) (-d, 0) =
          -fderiv ℝ (Function.uncurry u₀) (z, z) (d, 0) := by
        have : ((-d : E), (0 : E)) = -((d, 0) : E × E) := by ext <;> simp
        rw [this, map_neg]
      linarith
    exact le_antisymm hle hge
  have hcont_u : Continuous (fun α : ℝ =>
      fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0)) := by
    have hc1 : Continuous (fun α : ℝ => (y + α • d, y + α • d)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk
        (continuous_const.add (continuous_id.smul continuous_const))
    exact ((hu₀.continuous_fderiv (by simp)).comp hc1).clm_apply continuous_const
  have hcont_f : Continuous (fun α : ℝ => fderiv ℝ f₀ (y + α • d) d) := by
    have hc1 : Continuous (fun α : ℝ => y + α • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((hf₀.continuous_fderiv (by simp)).comp hc1).clm_apply continuous_const
  have h0y : y + (0 : ℝ) • d = y := by simp
  have ht1 : Filter.Tendsto (fun α : ℝ =>
      fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fderiv ℝ (Function.uncurry u₀) (y, y) (d, 0))) := by
    have h : Filter.Tendsto (fun α : ℝ =>
        fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fderiv ℝ (Function.uncurry u₀) (y + (0 : ℝ) • d, y + (0 : ℝ) • d) (d, 0))) :=
      (hcont_u.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0y] at h
  have ht2 : Filter.Tendsto (fun α : ℝ => fderiv ℝ f₀ (y + α • d) d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f₀ y d)) := by
    have h : Filter.Tendsto (fun α : ℝ => fderiv ℝ f₀ (y + α • d) d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f₀ (y + (0 : ℝ) • d) d)) :=
      (hcont_f.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0y] at h
  have hev : (fun α : ℝ => fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun α : ℝ => fderiv ℝ f₀ (y + α • d) d) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
    exact hmid α hα
  have heq : fderiv ℝ (Function.uncurry u₀) (y, y) (d, 0) = fderiv ℝ f₀ y d :=
    tendsto_nhds_unique (ht1.congr' hev) ht2
  rw [(hu_at y).fderiv]
  exact heq

-- ============================================================================
-- Part 4: Proofs of Claims 1, 2, 3, 4 (Prop 1, Thm 1, Cor 1, Prop 2)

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


private abbrev Box2Space := BlockSpace (fun _ : Fin 2 => 1)

private def box2X : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ => {v | v 0 ∈ Set.Icc (-1 : ℝ) 1}

private lemma box2X_closed (i : Fin 2) : IsClosed (box2X i) :=
  isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)

private lemma box2X_convex (i : Fin 2) : Convex ℝ (box2X i) := by
  intro x hx y hy a b ha hb hab
  change a * x 0 + b * y 0 ∈ Set.Icc (-1 : ℝ) 1
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

private lemma box2X_compact (i : Fin 2) : IsCompact (box2X i) := by
  have hsub : box2X i ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖v‖ = |v 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [hnorm]
    exact abs_le.mpr hv
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    (box2X_closed i) hsub

private lemma box2Set_compact : IsCompact (blockSet box2X) := by
  have hsub : blockSet box2X ⊆ Metric.closedBall (0 : Box2Space) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ 4 := by
      rw [Fin.sum_univ_two]
      have h0 : ‖x 0‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
          sq_abs]
        nlinarith [(hx 0).1, (hx 0).2]
      have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
          sq_abs]
        nlinarith [(hx 1).1, (hx 1).2]
      linarith
    calc Real.sqrt (∑ i : Fin 2, ‖x i‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsum
      _ = 2 := by norm_num
  exact (isCompact_closedBall (0 : Box2Space) 2).of_isClosed_subset
    (isClosed_blockSet box2X_closed) hsub

private lemma box2_zero_mem : (0 : Box2Space) ∈ blockSet box2X := fun _ => by
  change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num


private def cyclic2 (r : ℕ) : Finset (Fin 2) :=
  {⟨r % 2, Nat.mod_lt r (by norm_num)⟩}

private lemma cyclic2_oec : IsOverlappingEssCyclic 2 cyclic2 := by
  refine ⟨by norm_num, fun r => Finset.singleton_nonempty _, fun r => ?_⟩
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true, cyclic2,
    Finset.mem_singleton]
  fin_cases i <;> dsimp
  · by_cases h : r % 2 = 0
    · exact ⟨0, by norm_num, Fin.ext (show (0 : ℕ) = (r + 0) % 2 by omega)⟩
    · exact ⟨1, by norm_num, Fin.ext (show (0 : ℕ) = (r + 1) % 2 by omega)⟩
  · by_cases h : r % 2 = 0
    · exact ⟨1, by norm_num, Fin.ext (show (1 : ℕ) = (r + 1) % 2 by omega)⟩
    · exact ⟨0, by norm_num, Fin.ext (show (1 : ℕ) = (r + 0) % 2 by omega)⟩


private def SatisfiesAssumpB {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ) : Prop :=
  (∀ i, ∀ y ∈ blockSet X, u i (y i) y = f y) ∧
  (∀ i, ∀ xi ∈ X i, ∀ y ∈ blockSet X, f (blockUpdate y i xi) ≤ u i xi y) ∧
  (∀ i, ∀ y ∈ blockSet X, ∀ di, y i + di ∈ X i →
    dirDeriv (fun xi => u i xi y) (y i) di = dirDeriv f y (blockDir i di)) ∧
  (∀ i, ContinuousOn (Function.uncurry (u i)) (X i ×ˢ blockSet X))

private noncomputable def ce2_f (x : Box2Space) : ℝ :=
  max (max (x 1 0 - 2 * x 0 0) (x 0 0 - 2 * x 1 0))
    (-(1 / 2 : ℝ) - (1 / 8 : ℝ) * (x 0 0 + x 1 0))

private noncomputable def ce2_u (i : Fin 2) (xi : EuclideanSpace ℝ (Fin 1)) (y : Box2Space) : ℝ :=
  ce2_f (blockUpdate y i xi) + (xi 0 - y i 0) ^ 2

private noncomputable def ce2_uOverlap (_ : Finset (Fin 2)) (x y : Box2Space) : ℝ :=
  ce2_f x + ((x 0 0 - y 0 0) ^ 2 + (x 1 0 - y 1 0) ^ 2)

private def ce2_onePt : Box2Space :=
  WithLp.toLp 2 (fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ)))

private lemma ce2_f_continuous : Continuous ce2_f := by
  have hc0 : Continuous (fun x : Box2Space => x 0 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (PiLp.continuous_apply 2 _ 0)
  have hc1 : Continuous (fun x : Box2Space => x 1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (PiLp.continuous_apply 2 _ 1)
  unfold ce2_f
  exact ((hc1.sub (continuous_const.mul hc0)).max (hc0.sub (continuous_const.mul hc1))).max
    (continuous_const.sub (continuous_const.mul (hc0.add hc1)))

private lemma ce2_f_convex : ConvexOn ℝ (blockSet box2X) ce2_f := by
  refine ⟨convex_blockSet box2X_convex, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h0 : (a • x + b • y) 0 0 = a * x 0 0 + b * y 0 0 := rfl
  have h1 : (a • x + b • y) 1 0 = a * x 1 0 + b * y 1 0 := rfl
  unfold ce2_f
  rw [h0, h1]
  have hx1 : x 1 0 - 2 * x 0 0 ≤ ce2_f x :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hx2 : x 0 0 - 2 * x 1 0 ≤ ce2_f x :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hx3 : -(1 / 2 : ℝ) - (1 / 8 : ℝ) * (x 0 0 + x 1 0) ≤ ce2_f x := le_max_right _ _
  have hy1 : y 1 0 - 2 * y 0 0 ≤ ce2_f y :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hy2 : y 0 0 - 2 * y 1 0 ≤ ce2_f y :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hy3 : -(1 / 2 : ℝ) - (1 / 8 : ℝ) * (y 0 0 + y 1 0) ≤ ce2_f y := le_max_right _ _
  unfold ce2_f at hx1 hx2 hx3 hy1 hy2 hy3
  apply max_le
  · apply max_le <;> nlinarith
  · nlinarith

private lemma ce2_onePt_mem : ce2_onePt ∈ blockSet box2X := fun _ => by
  change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num

private lemma ce2_f_onePt : ce2_f ce2_onePt = -(3 / 4 : ℝ) := by
  have h0 : ce2_onePt 0 0 = 1 := rfl
  have h1 : ce2_onePt 1 0 = 1 := rfl
  unfold ce2_f; rw [h0, h1]; norm_num

private lemma ce2_f_ge_onePt {x : Box2Space} (hx : x ∈ blockSet box2X) :
    ce2_f ce2_onePt ≤ ce2_f x := by
  rw [ce2_f_onePt]
  have hle : -(1 / 2 : ℝ) - (1 / 8 : ℝ) * (x 0 0 + x 1 0) ≤ ce2_f x := le_max_right _ _
  linarith [(hx 0).2, (hx 1).2]

private lemma ce2_stationary_iff (z : Box2Space) :
    IsStationaryPt ce2_f (blockSet box2X) z ↔ z = ce2_onePt := by
  constructor
  · intro ⟨hz_mem, hz_stat⟩
    by_contra hne
    have hlt : ce2_f ce2_onePt < ce2_f z := by
      have hnot_both : ¬ (z 0 0 = 1 ∧ z 1 0 = 1) := by
        intro ⟨h0, h1⟩
        apply hne
        ext k j
        fin_cases k <;> fin_cases j
        · exact h0
        · exact h1
      have hsum : z 0 0 + z 1 0 < 2 := by
        have h0le := (hz_mem 0).2
        have h1le := (hz_mem 1).2
        by_contra hge
        push Not at hge
        exact hnot_both ⟨by linarith, by linarith⟩
      have hge3 : -(1 / 2 : ℝ) - (1 / 8 : ℝ) * (z 0 0 + z 1 0) ≤ ce2_f z := le_max_right _ _
      rw [ce2_f_onePt]; linarith
    have hdir_mem : z + (ce2_onePt - z) ∈ blockSet box2X := by
      simpa using ce2_onePt_mem
    have hnonneg := hz_stat (ce2_onePt - z) hdir_mem
    have hupper : dirDeriv ce2_f z (ce2_onePt - z) ≤ ((ce2_f ce2_onePt - ce2_f z : ℝ) : EReal) := by
      unfold dirDeriv
      refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
      intro b hb
      obtain ⟨t, ht_le, ht_mem⟩ := (hb.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
      refine ht_le.trans ?_
      have heq : z + t • (ce2_onePt - z) = (1 - t) • z + t • ce2_onePt := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hconv := ce2_f_convex.2 hz_mem ce2_onePt_mem
        (by linarith [ht_mem.2] : (0 : ℝ) ≤ 1 - t) (ht_mem.1.le : (0 : ℝ) ≤ t) (by ring)
      simp only [smul_eq_mul] at hconv
      rw [← heq] at hconv
      have hslope : (ce2_f (z + t • (ce2_onePt - z)) - ce2_f z) / t ≤ ce2_f ce2_onePt - ce2_f z := by
        rw [div_le_iff₀ ht_mem.1]; linarith
      exact_mod_cast hslope
    have hneg : ((ce2_f ce2_onePt - ce2_f z : ℝ) : EReal) < 0 := by
      exact_mod_cast sub_neg.mpr hlt
    exact not_lt_of_ge (hnonneg.trans hupper) hneg
  · intro hz
    subst hz
    exact ⟨ce2_onePt_mem, fun d hd =>
      dirDeriv_nonneg_of_min (convex_blockSet box2X_convex) ce2_onePt_mem hd
        (fun w hw => ce2_f_ge_onePt hw)⟩

private lemma ce2_assumpB : SatisfiesAssumpB box2X ce2_f ce2_u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i y _; simp [ce2_u, blockUpdate_self]
  · intro i xi _ y _; dsimp only [ce2_u]; linarith [sq_nonneg (xi 0 - y i 0)]
  · intro i y _ di _
    have hq : Filter.Tendsto
        (fun t : ℝ => (((y i + t • di) 0 - y i 0) ^ 2 - (y i 0 - y i 0) ^ 2) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ => (di 0) ^ 2 * t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
          ((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul ((di 0) ^ 2))
        rwa [mul_zero] at h
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hcoord : (y i + t • di) 0 = y i 0 + t * di 0 := rfl
      rw [hcoord]
      field_simp [ht.ne']
      ring
    have heq := dirDeriv_add_zero_deriv (g := fun xi => ce2_f (blockUpdate y i xi))
      (q := fun xi => (xi 0 - y i 0) ^ 2) hq
    rw [show (fun xi => ce2_u i xi y) = (fun xi => ce2_f (blockUpdate y i xi) +
        (xi 0 - y i 0) ^ 2) from rfl, heq]
    unfold dirDeriv
    congr 1
    funext t
    dsimp only
    have h1 : blockUpdate y i (y i + t • di) = y + t • blockDir (m := fun _ : Fin 2 => 1) i di := by
      rw [← add_blockDir_eq_blockUpdate, smul_blockDir]
    rw [blockUpdate_self y i, h1]
  · intro i
    have hcont_upd : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space =>
        blockUpdate p.2 i p.1) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      by_cases hki : k = i
      · subst hki
        have : (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space =>
            Function.update (WithLp.ofLp p.2) k p.1 k) = Prod.fst := by
          ext p j; simp
        rw [this]; exact continuous_fst
      · have : (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space =>
            Function.update (WithLp.ofLp p.2) i p.1 k) = fun p => p.2 k := by
          ext p j; simp [hki]
        rw [this]; exact (PiLp.continuous_apply 2 _ k).comp continuous_snd
    have hcont_sq : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space =>
        (p.1 0 - p.2 i 0) ^ 2) := by
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space => p.1 0) :=
        (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space => p.2 i 0) :=
        (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
      fun_prop
    exact ((ce2_f_continuous.comp hcont_upd).add hcont_sq).continuousOn

private lemma ce2_unique (i : Fin 2) {y : Box2Space} (hy : y ∈ blockSet box2X) :
    ∃! xi, xi ∈ box2X i ∧ ∀ wi ∈ box2X i, ce2_u i xi y ≤ ce2_u i wi y := by
  have hcont : ContinuousOn (fun xi => ce2_u i xi y) (box2X i) := by
    have h1 := ce2_assumpB.2.2.2 i
    change ContinuousOn (Function.uncurry (ce2_u i) ∘ fun xi => (xi, y)) (box2X i)
    exact h1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun xi hxi => ⟨hxi, hy⟩)
  obtain ⟨x0, hx0_mem, hx0_min⟩ := (box2X_compact i).exists_isMinOn
    ⟨y i, hy i⟩ hcont
  refine ⟨x0, ⟨hx0_mem, fun wi hwi => hx0_min hwi⟩, fun wi ⟨hwi_mem, hwi_min⟩ => ?_⟩
  by_contra hne
  have hne0 : wi 0 ≠ x0 0 := fun heq => hne (by ext j; fin_cases j; exact heq)
  let mid : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • wi + (1 / 2 : ℝ) • x0
  have hmid_mem : mid ∈ box2X i :=
    box2X_convex i hwi_mem hx0_mem (by norm_num) (by norm_num) (by norm_num)
  have hupd_mid : blockUpdate y i mid =
      (1 / 2 : ℝ) • blockUpdate y i wi + (1 / 2 : ℝ) • blockUpdate y i x0 := by
    ext k j
    by_cases hki : k = i
    · subst hki; simp [mid, blockUpdate]
    · simp only [blockUpdate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Function.update_of_ne hki]
      ring
  have hupd_wi : blockUpdate y i wi ∈ blockSet box2X := fun k => by
    by_cases hki : k = i
    · rw [hki]; change blockUpdate y i wi i ∈ box2X i; rwa [blockUpdate_apply_self]
    · simp [blockUpdate_apply_ne y hki, hy k]
  have hupd_x0 : blockUpdate y i x0 ∈ blockSet box2X := fun k => by
    by_cases hki : k = i
    · rw [hki]; change blockUpdate y i x0 i ∈ box2X i; rwa [blockUpdate_apply_self]
    · simp [blockUpdate_apply_ne y hki, hy k]
  have hf_mid := ce2_f_convex.2 hupd_wi hupd_x0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hf_mid
  rw [← hupd_mid] at hf_mid
  have hsq_mid : (mid 0 - y i 0) ^ 2 < (1 / 2 : ℝ) * (wi 0 - y i 0) ^ 2 +
      (1 / 2 : ℝ) * (x0 0 - y i 0) ^ 2 := by
    have hmc : mid 0 = (1 / 2 : ℝ) * wi 0 + (1 / 2 : ℝ) * x0 0 := rfl
    rw [hmc]
    have hpos : 0 < (wi 0 - x0 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne0)
    nlinarith
  have hstrict : ce2_u i mid y < (1 / 2 : ℝ) * ce2_u i wi y + (1 / 2 : ℝ) * ce2_u i x0 y := by
    dsimp only [ce2_u]; linarith
  have hle1 : ce2_u i wi y ≤ ce2_u i mid y := hwi_min mid hmid_mem
  have hle2 : ce2_u i x0 y ≤ ce2_u i mid y := hx0_min hmid_mem
  linarith

private lemma ce2_zero_block_min (i : Fin 2) (xi : EuclideanSpace ℝ (Fin 1)) :
    ce2_u i 0 (0 : Box2Space) ≤ ce2_u i xi (0 : Box2Space) := by
  have h0 : ce2_u i 0 (0 : Box2Space) = 0 := by
    have hupd : blockUpdate (0 : Box2Space) i 0 = 0 := blockUpdate_self 0 i
    dsimp only [ce2_u]
    rw [hupd]
    have hz : ∀ k : Fin 2, (0 : Box2Space) k 0 = 0 := fun _ => rfl
    unfold ce2_f; simp [hz]
  rw [h0]
  have hf_nn : 0 ≤ ce2_f (blockUpdate (0 : Box2Space) i xi) := by
    fin_cases i <;> dsimp
    · have h1 : (blockUpdate (0 : Box2Space) 0 xi) 0 0 = xi 0 := rfl
      have h2 : (blockUpdate (0 : Box2Space) 0 xi) 1 0 = 0 := rfl
      unfold ce2_f; rw [h1, h2]
      by_cases h : 0 ≤ xi 0
      · exact le_trans (by linarith : (0 : ℝ) ≤ xi 0 - 2 * 0)
          ((le_max_right _ _).trans (le_max_left _ _))
      · exact le_trans (by linarith : (0 : ℝ) ≤ 0 - 2 * xi 0)
          ((le_max_left _ _).trans (le_max_left _ _))
    · have h1 : (blockUpdate (0 : Box2Space) 1 xi) 0 0 = 0 := rfl
      have h2 : (blockUpdate (0 : Box2Space) 1 xi) 1 0 = xi 0 := rfl
      unfold ce2_f; rw [h1, h2]
      by_cases h : 0 ≤ xi 0
      · exact le_trans (by linarith : (0 : ℝ) ≤ xi 0 - 2 * 0)
          ((le_max_left _ _).trans (le_max_left _ _))
      · exact le_trans (by linarith : (0 : ℝ) ≤ 0 - 2 * xi 0)
          ((le_max_right _ _).trans (le_max_left _ _))
  dsimp only [ce2_u]
  linarith [sq_nonneg (xi 0 - (0 : Box2Space) i 0)]

private lemma ce2_infDist_pos :
    0 < Metric.infDist (0 : Box2Space) {z | IsStationaryPt ce2_f (blockSet box2X) z} := by
  have hset : {z | IsStationaryPt ce2_f (blockSet box2X) z} = {ce2_onePt} := by
    ext z; exact ce2_stationary_iff z
  rw [hset, Metric.infDist_singleton]
  have hne : (0 : Box2Space) ≠ ce2_onePt := by
    intro h
    have h0 : (0 : Box2Space) 0 0 = ce2_onePt 0 0 :=
      congrFun (congrArg WithLp.ofLp (congrFun (congrArg WithLp.ofLp h) 0)) 0
    have hl : (0 : Box2Space) 0 0 = 0 := rfl
    have hr : ce2_onePt 0 0 = 1 := rfl
    linarith
  exact dist_pos.mpr hne



-- ============================================================================
-- Proof of Claim 1 (Proposition 1)
-- ============================================================================

theorem prove_claim_1 : claim_1 := by
  intro m X f₀ f₁ u₀ _ hconv hf₀ hu₀ _ htight hub
  refine ⟨fun y hy => ?_, fun x hx y hy => ?_, fun y hy d hyd => ?_⟩
  · dsimp only; rw [htight y hy]
  · dsimp only; linarith [hub x hx y hy]
  · have hfu : HasFDerivAt (fun x => u₀ x y) (fderiv ℝ (fun x => u₀ x y) y) y := by
      have hdiff := (hu₀.differentiable (by simp) (y, y)).hasFDerivAt
      have hinl : HasFDerivAt (fun x => (x, y)) (ContinuousLinearMap.inl ℝ _ _) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const y y)
      exact (hdiff.comp (f := fun x => (x, y)) y hinl).differentiableAt.hasFDerivAt
    have hff : HasFDerivAt f₀ (fderiv ℝ f₀ y) y := (hf₀.differentiable (by simp) y).hasFDerivAt
    have htu := tendsto_slope_of_hasFDerivAt hfu d
    have htf := tendsto_slope_of_hasFDerivAt hff d
    have heq_fd := fderiv_eq_of_tight_upper_bound hconv hf₀ hu₀ htight hub hy hyd
    have hq : Filter.Tendsto
        (fun t : ℝ => ((u₀ (y + t • d) y - f₀ (y + t • d)) - (u₀ y y - f₀ y)) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsub := htu.sub htf
      rw [heq_fd, sub_self] at hsub
      refine hsub.congr fun t => ?_
      ring
    have hdd := dirDeriv_add_zero_deriv (g := fun x => f₀ x + f₁ x) (q := fun x => u₀ x y - f₀ x) hq
    have hfun : (fun x => (f₀ x + f₁ x) + (u₀ x y - f₀ x)) = (fun x => u₀ x y + f₁ x) := by
      ext x; ring
    simpa [hfun] using hdd

-- ============================================================================
-- Refutation of Claim 2 (Proposition 2: missing C^1 hypothesis on u_{0,i})
-- ============================================================================

theorem refute_claim_2 : ¬ claim_2 := by
  intro hclaim
  let X : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)) := fun _ => Set.univ
  let f₀ : BlockSpace (fun _ : Fin 1 => 1) → ℝ := fun _ => 0
  let f₁ : BlockSpace (fun _ : Fin 1 => 1) → ℝ := fun _ => 0
  let u₀ : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → BlockSpace (fun _ : Fin 1 => 1) → ℝ :=
    fun _ xi y => |xi 0 - y 0 0|
  have hf₁_dd : ∀ x ∈ blockSet X, ∀ d : BlockSpace (fun _ : Fin 1 => 1),
      x + d ∈ blockSet X → ∃ L : ℝ, dirDeriv f₁ x d = (L : EReal) := by
    intro x _ d _
    refine ⟨0, dirDeriv_eq_of_tendsto ?_⟩
    simpa [f₁] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
  have hres := hclaim X f₀ f₁ u₀
    (fun _ => isClosed_univ) (fun _ => convex_univ) contDiff_const hf₁_dd
    (fun i y _ => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp [u₀, f₀])
    (fun i xi _ y _ => abs_nonneg _)
  let d₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hb3 := hres.2.2 0 0 (fun _ => Set.mem_univ _) d₀ (Set.mem_univ _)
  change dirDeriv (fun xi => u₀ 0 xi 0 + f₁ (blockUpdate 0 0 xi)) 0 d₀ =
      dirDeriv (fun x => f₀ x + f₁ x) 0 (blockDir 0 d₀) at hb3
  have hlhs : dirDeriv (fun xi => u₀ 0 xi 0 + f₁ (blockUpdate 0 0 xi)) 0 d₀ = (1 : EReal) := by
    refine dirDeriv_eq_of_tendsto ?_
    have h1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hval : ((0 : EuclideanSpace ℝ (Fin 1)) + t • d₀) 0 = t := by
      change (0 : ℝ) + t * 1 = t; ring
    have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    have hz2 : (0 : BlockSpace (fun _ : Fin 1 => 1)) 0 0 = 0 := rfl
    dsimp only [u₀, f₁]
    rw [hval, hz, hz2]
    simp [abs_of_pos ht, ht.ne']
  have hrhs : dirDeriv (fun x => f₀ x + f₁ x) 0 (blockDir 0 d₀) = (0 : EReal) := by
    refine dirDeriv_eq_of_tendsto ?_
    simp [f₀, f₁]
  rw [hlhs, hrhs] at hb3
  have h10 : (1 : ℝ) = 0 := EReal.coe_eq_coe_iff.mp hb3
  norm_num at h10

-- ============================================================================
-- Refutation of Claim 3 (Corollary 2(b))
-- ============================================================================

theorem refute_claim_3 : ¬ claim_3 := by
  intro hclaim
  have hB : SatisfiesAssumpBForBlocks cyclic2 box2X ce2_f ce2_uOverlap := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r y _; simp [ce2_uOverlap]
    · intro r y _ x _; dsimp only [ce2_uOverlap]
      nlinarith [sq_nonneg (x 0 0 - y 0 0), sq_nonneg (x 1 0 - y 1 0)]
    · intro r y _ d _
      have hq : Filter.Tendsto
          (fun t : ℝ => ((((y + t • d) 0 0 - y 0 0) ^ 2 + ((y + t • d) 1 0 - y 1 0) ^ 2) -
            ((y 0 0 - y 0 0) ^ 2 + (y 1 0 - y 1 0) ^ 2)) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h0 : Filter.Tendsto (fun t : ℝ => ((d 0 0) ^ 2 + (d 1 0) ^ 2) * t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
            ((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul ((d 0 0) ^ 2 + (d 1 0) ^ 2))
          rwa [mul_zero] at h
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have h0c : (y + t • d) 0 0 = y 0 0 + t * d 0 0 := rfl
        have h1c : (y + t • d) 1 0 = y 1 0 + t * d 1 0 := rfl
        rw [h0c, h1c]
        field_simp [ht.ne']
        ring
      exact dirDeriv_add_zero_deriv (g := ce2_f)
        (q := fun x => (x 0 0 - y 0 0) ^ 2 + (x 1 0 - y 1 0) ^ 2) hq
    · intro r
      have hcont_sq : Continuous (fun p : Box2Space × Box2Space =>
          (p.1 0 0 - p.2 0 0) ^ 2 + (p.1 1 0 - p.2 1 0) ^ 2) := by
        have ha0 : Continuous (fun p : Box2Space × Box2Space => p.1 0 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
        have ha1 : Continuous (fun p : Box2Space × Box2Space => p.1 1 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)
        have hb0 : Continuous (fun p : Box2Space × Box2Space => p.2 0 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
        have hb1 : Continuous (fun p : Box2Space × Box2Space => p.2 1 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)
        fun_prop
      exact ((ce2_f_continuous.comp continuous_fst).add hcont_sq).continuousOn
  have hval_eq : ∀ r (y v : Box2Space), v ∈ blockSlice box2X y (cyclic2 r) →
      ce2_uOverlap (cyclic2 r) v y =
        ce2_u ⟨r % 2, Nat.mod_lt r (by norm_num)⟩ (v ⟨r % 2, Nat.mod_lt r (by norm_num)⟩) y := by
    intro r y v hv
    let i : Fin 2 := ⟨r % 2, Nat.mod_lt r (by norm_num)⟩
    have hsame : v = blockUpdate y i (v i) := by
      ext k j
      by_cases hki : k = i
      · subst hki; simp [blockUpdate]
      · have hnot : k ∉ cyclic2 r := by simp [cyclic2, i, hki]
        simp [blockUpdate, hki, hv.2 k hnot]
    have hquad : (v 0 0 - y 0 0) ^ 2 + (v 1 0 - y 1 0) ^ 2 = (v i 0 - y i 0) ^ 2 := by
      have hcases : i = 0 ∨ i = 1 := by
        rcases i with ⟨val, hlt⟩
        interval_cases val
        · left; rfl
        · right; rfl
      rcases hcases with hi | hi
      · have h1 : v 1 = y 1 := hv.2 1 (by
          simp only [cyclic2, Finset.mem_singleton]
          change (1 : Fin 2) ≠ i
          rw [hi]; decide)
        rw [hi, h1]; ring
      · have h0 : v 0 = y 0 := hv.2 0 (by
          simp only [cyclic2, Finset.mem_singleton]
          change (0 : Fin 2) ≠ i
          rw [hi]; decide)
        rw [hi, h0]; ring
    dsimp only [ce2_uOverlap, ce2_u]
    rw [← hsame, hquad]
  have hseq : IsBSUMOverlapSeq box2X cyclic2 ce2_uOverlap (fun _ => (0 : Box2Space)) := by
    refine ⟨box2_zero_mem, fun r => ⟨⟨box2_zero_mem, fun _ _ => rfl⟩, fun w hw => ?_⟩⟩
    rw [hval_eq r 0 0 ⟨box2_zero_mem, fun _ _ => rfl⟩, hval_eq r 0 w hw]
    exact ce2_zero_block_min ⟨r % 2, Nat.mod_lt r (by norm_num)⟩ (w ⟨r % 2, Nat.mod_lt r (by norm_num)⟩)
  have hcomp : IsCompact {w ∈ blockSet box2X | ce2_f w ≤ ce2_f (0 : Box2Space)} :=
    box2Set_compact.of_isClosed_subset
      ((isClosed_blockSet box2X_closed).inter (isClosed_le ce2_f_continuous continuous_const))
      (fun _ hw => hw.1)
  have huniq : ∀ r,
      ∃! w, w ∈ blockSlice box2X (0 : Box2Space) (cyclic2 r) ∧
        ∀ v ∈ blockSlice box2X (0 : Box2Space) (cyclic2 r),
          ce2_uOverlap (cyclic2 r) w 0 ≤ ce2_uOverlap (cyclic2 r) v 0 := by
    intro r
    let i : Fin 2 := ⟨r % 2, Nat.mod_lt r (by norm_num)⟩
    obtain ⟨xi0, ⟨hxi0_mem, hxi0_min⟩, hxi0_uniq⟩ := ce2_unique i box2_zero_mem
    let w0 : Box2Space := blockUpdate 0 i xi0
    have hw0_slice : w0 ∈ blockSlice box2X (0 : Box2Space) (cyclic2 r) := by
      refine ⟨fun k => ?_, fun k hk => ?_⟩
      · by_cases hki : k = i
        · rw [hki]; change blockUpdate (0 : Box2Space) i xi0 i ∈ box2X i; rwa [blockUpdate_apply_self]
        · rw [show w0 k = (0 : Box2Space) k from blockUpdate_apply_ne (0 : Box2Space) hki xi0]
          exact box2_zero_mem k
      · have hne : k ≠ i := fun h => hk (by simp [cyclic2, i, h])
        exact blockUpdate_apply_ne (0 : Box2Space) hne xi0
    refine ⟨w0, ⟨hw0_slice, fun v hv => ?_⟩, fun v ⟨hv_slice, hv_min⟩ => ?_⟩
    · rw [hval_eq r 0 w0 hw0_slice, hval_eq r 0 v hv]
      have : w0 i = xi0 := blockUpdate_apply_self (0 : Box2Space) i xi0
      rw [this]; exact hxi0_min (v i) (hv.1 i)
    · have hvi : v i = xi0 := hxi0_uniq (v i) ⟨hv_slice.1 i, fun wi hwi => by
        let wv : Box2Space := blockUpdate (0 : Box2Space) i wi
        have hwv_slice : wv ∈ blockSlice box2X (0 : Box2Space) (cyclic2 r) := by
          refine ⟨fun k => ?_, fun k hk => ?_⟩
          · by_cases hki : k = i
            · rw [hki]; change blockUpdate (0 : Box2Space) i wi i ∈ box2X i; rwa [blockUpdate_apply_self]
            · rw [show wv k = (0 : Box2Space) k from blockUpdate_apply_ne (0 : Box2Space) hki wi]
              exact box2_zero_mem k
          · have hne : k ≠ i := fun h => hk (by simp [cyclic2, i, h])
            exact blockUpdate_apply_ne (0 : Box2Space) hne wi
        have hle := hv_min wv hwv_slice
        rw [hval_eq r 0 v hv_slice, hval_eq r 0 wv hwv_slice, blockUpdate_apply_self] at hle
        exact hle⟩
      ext k j
      by_cases hki : k = i
      · subst hki; rw [hvi, blockUpdate_apply_self]
      · have hnot : k ∉ cyclic2 r := by simp [cyclic2, i, hki]
        rw [hv_slice.2 k hnot, blockUpdate_apply_ne (0 : Box2Space) hki]
  have hreg : ∀ z, IsStationaryPt ce2_f (blockSet box2X) z →
      IsRegularWrtBlocks ce2_f box2X (Set.range cyclic2) z :=
    fun z hz => ⟨hz.1, fun d hd _ => hz.2 d hd⟩
  have htend := hclaim 2 cyclic2 box2X ce2_f ce2_uOverlap (fun _ => 0)
    box2X_closed box2X_convex cyclic2_oec hB hseq hcomp huniq hreg
  have heq : Metric.infDist (0 : Box2Space) {z | IsStationaryPt ce2_f (blockSet box2X) z} = 0 :=
    tendsto_nhds_unique tendsto_const_nhds htend
  linarith [ce2_infDist_pos]

-- ============================================================================
-- Refutation of Claim 4 (Corollary 3: missing continuity of h + Fig. 3 indices)
-- ============================================================================

private abbrev Space1 := BlockSpace (fun _ : Fin 1 => 1)

private def mkS1 (t : ℝ) : Space1 :=
  WithLp.toLp 2 (fun _ => WithLp.toLp 2 (fun _ => t))

private lemma space1_ext_coord {a b : Space1} (h : a 0 0 = b 0 0) : a = b := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj; exact h

private def ce3_X : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ => {v | v 0 ∈ Set.Icc (0 : ℝ) 1}

private def ce3_ϑ : ℕ → Finset (Fin 1) := fun _ => {0}

private noncomputable def ce3_fCLM : Space1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp
    (LinearMap.mkContinuous
      ({ toFun := fun x : Space1 => x 0
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Space1 →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      1 (fun x => by
        rw [one_mul]
        exact PiLp.norm_apply_le x 0))

private noncomputable def ce3_f (x : Space1) : ℝ := ce3_fCLM x

private noncomputable def ce3_M (t : ℝ) : ℝ :=
  if (1 / 2 : ℝ) < t then 1 / (t - 1 / 2) else 1

private lemma ce3_M_pos (t : ℝ) : 0 < ce3_M t := by
  unfold ce3_M
  split_ifs with h
  · exact one_div_pos.mpr (sub_pos.mpr h)
  · norm_num

private noncomputable def ce3_h (_ : Finset (Fin 1)) (w y : Space1) : ℝ :=
  (w 0 0 - y 0 0) + ce3_M (y 0 0) * (w 0 0 - y 0 0) ^ 2

private noncomputable def ce3_x (r : ℕ) : Space1 :=
  mkS1 ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1))

private noncomputable def ce3_z : Space1 := mkS1 (1 / 2 : ℝ)

theorem refute_claim_4 : ¬ claim_4 := by
  intro hclaim
  have hclosed : ∀ i : Fin 1, IsClosed (ce3_X i) := fun _ =>
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
  have hconv : ∀ i : Fin 1, Convex ℝ (ce3_X i) := by
    intro _ x hx y hy a b ha hb hab
    change a * x 0 + b * y 0 ∈ Set.Icc (0 : ℝ) 1
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hoec : IsOverlappingEssCyclic 1 ce3_ϑ := by
    refine ⟨by norm_num, fun _ => Finset.singleton_nonempty _, fun r => ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [ce3_ϑ]
  have hf : ContDiff ℝ 1 ce3_f := ce3_fCLM.contDiff
  have h18 : ∀ r, ∀ y ∈ blockSet ce3_X, ∀ d, y + d ∈ blockSlice ce3_X y (ce3_ϑ r) →
      dirDeriv (fun w => ce3_h (ce3_ϑ r) w y) y d = dirDeriv ce3_f y d := by
    intro r y _ d _
    have hlhs : dirDeriv (fun w => ce3_h (ce3_ϑ r) w y) y d = (d 0 0 : EReal) := by
      refine dirDeriv_eq_of_tendsto ?_
      have hlin : Filter.Tendsto (fun t : ℝ => d 0 0 + ce3_M (y 0 0) * (d 0 0) ^ 2 * t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (d 0 0)) := by
        have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
          (((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul (ce3_M (y 0 0) * (d 0 0) ^ 2)).const_add (d 0 0))
        simpa using h
      refine hlin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hc : (y + t • d) 0 0 = y 0 0 + t * d 0 0 := rfl
      dsimp only [ce3_h]
      rw [hc]
      field_simp [ht.ne']
      ring
    have hrhs : dirDeriv ce3_f y d = (d 0 0 : EReal) :=
      dirDeriv_of_hasFDerivAt (ce3_fCLM.hasFDerivAt (x := y)) d
    rw [hlhs, hrhs]
  have hstrict : ∀ r, ∀ y ∈ blockSet ce3_X,
      StrictConvexOn ℝ (blockSlice ce3_X y (ce3_ϑ r)) (fun w => ce3_h (ce3_ϑ r) w y) := by
    intro r y _
    refine ⟨convex_blockSlice hconv y (ce3_ϑ r), fun a _ b _ hab u v hu hv huv => ?_⟩
    have hne : a 0 0 ≠ b 0 0 := fun h => hab (space1_ext_coord h)
    have hsq : 0 < (a 0 0 - b 0 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hM : 0 < ce3_M (y 0 0) := ce3_M_pos (y 0 0)
    have hcomb : (u • a + v • b) 0 0 = u * a 0 0 + v * b 0 0 := rfl
    dsimp only [ce3_h]
    rw [hcomb]
    have hdiff :
        (u * ((a 0 0 - y 0 0) + ce3_M (y 0 0) * (a 0 0 - y 0 0) ^ 2) +
          v * ((b 0 0 - y 0 0) + ce3_M (y 0 0) * (b 0 0 - y 0 0) ^ 2)) -
        (((u * a 0 0 + v * b 0 0) - y 0 0) +
          ce3_M (y 0 0) * ((u * a 0 0 + v * b 0 0) - y 0 0) ^ 2) =
        ce3_M (y 0 0) * u * v * (a 0 0 - b 0 0) ^ 2 := by
      have hv1 : v = 1 - u := by linarith
      rw [hv1]; ring
    have hpos : 0 < ce3_M (y 0 0) * u * v * (a 0 0 - b 0 0) ^ 2 := by positivity
    simp only [smul_eq_mul]
    linarith
  have hx_mem : ∀ r : ℕ, ce3_x r ∈ blockSet ce3_X := by
    intro r i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1) ∈ Set.Icc (0 : ℝ) 1
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
    have hp1 : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) := pow_succ (1 / 2 : ℝ) r
        _ ≤ 1 * (1 / 2 : ℝ) := by
          have : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        _ = 1 / 2 := one_mul _
    constructor <;> linarith
  have hBSCA : IsBSCAOverlapSeqPrinted ce3_X ce3_ϑ ce3_f ce3_h (1 / 2) (1 / 2) 1 ce3_x := by
    refine ⟨hx_mem 0, fun r => ?_⟩
    refine ⟨ce3_x (r + 1), ce3_x (r + 1), 0, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, hx_mem (r + 1)⟩
    · refine ⟨hx_mem (r + 1), fun k hk => ?_⟩
      exfalso; exact hk (by simp [ce3_ϑ, Subsingleton.elim k 0])
    · intro w _
      let δ : ℝ := (1 / 2 : ℝ) ^ (r + 1)
      have hδ : 0 < δ := by positivity
      have ha : ce3_x r 0 0 = 1 / 2 + δ := rfl
      have hb : ce3_x (r + 1) 0 0 = 1 / 2 + δ / 2 := by
        change (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 2) = 1 / 2 + (1 / 2 : ℝ) ^ (r + 1) / 2
        rw [pow_succ]; ring
      have hM : ce3_M (ce3_x r 0 0) = 1 / δ := by
        unfold ce3_M
        rw [ha, if_pos (by linarith)]
        ring_nf
      dsimp only [ce3_h]
      rw [hM, ha, hb]
      have hid :
          ((w 0 0 - (1 / 2 + δ)) + 1 / δ * (w 0 0 - (1 / 2 + δ)) ^ 2) -
          (((1 / 2 + δ / 2) - (1 / 2 + δ)) + 1 / δ * ((1 / 2 + δ / 2) - (1 / 2 + δ)) ^ 2) =
          (1 / δ) * (w 0 0 - (1 / 2 + δ / 2)) ^ 2 := by
        field_simp [hδ.ne']
        ring
      have hnn : 0 ≤ (1 / δ) * (w 0 0 - (1 / 2 + δ / 2)) ^ 2 := by positivity
      linarith
    · intro k hk
      exfalso; exact hk (by simp [ce3_ϑ, Subsingleton.elim k 0])
    · simp only [sub_self, smul_zero, add_zero, map_zero, mul_zero, ge_iff_le, le_refl]
    · intro j hj; omega
    · simp only [pow_zero, mul_one, one_smul, add_sub_cancel]
  have hlim : Filter.Tendsto ce3_x Filter.atTop (nhds ce3_z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Filter.Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact h0.comp (Filter.tendsto_add_atTop_nat 1)
    rcases Metric.tendsto_atTop.mp hpow ε hε with ⟨N, hN⟩
    refine ⟨N, fun r hr => ?_⟩
    have hdist : dist (ce3_x r) ce3_z = (1 / 2 : ℝ) ^ (r + 1) := by
      rw [dist_eq_norm, PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hnorm : ‖(ce3_x r - ce3_z) 0‖ = (1 / 2 : ℝ) ^ (r + 1) := by
        rw [EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
          sq_abs]
        have hc : (ce3_x r - ce3_z) 0 0 = (1 / 2 : ℝ) ^ (r + 1) := by
          change ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1)) - (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (r + 1)
          ring
        rw [hc, Real.sqrt_sq (by positivity)]
      rw [hnorm, Real.sqrt_sq (by positivity)]
    rw [hdist]
    have hlt := hN r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt
  have hstat := hclaim 1 ce3_ϑ ce3_X ce3_f ce3_h (1 / 2) (1 / 2) 1 ce3_x
    hclosed hconv hoec hf h18 hstrict
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hBSCA ce3_z ⟨id, strictMono_id, hlim⟩
  let dneg : Space1 := mkS1 (-(1 / 2 : ℝ))
  have hfeas : ce3_z + dneg ∈ blockSet ce3_X := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (1 / 2 : ℝ) + -(1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    norm_num
  have hge := hstat.2 dneg hfeas
  have hdd : dirDeriv ce3_f ce3_z dneg = ((-(1 / 2 : ℝ) : ℝ) : EReal) :=
    dirDeriv_of_hasFDerivAt (ce3_fCLM.hasFDerivAt (x := ce3_z)) dneg
  rw [hdd] at hge
  have hle : (0 : ℝ) ≤ -(1 / 2 : ℝ) := EReal.coe_le_coe_iff.mp hge
  norm_num at hle

end Audit.A7472
