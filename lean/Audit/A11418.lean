import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11418

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- L518–528. The point mass has position p. The cone order Ay ≼ b means b − Ay ∈ K.
def obstacle (A : X →L[ℝ] Y) (b : Y) (K : Set Y) : Set X :=
  {x | b - A x ∈ K}

def dualOK (K : Set Y) (l : Y →L[ℝ] ℝ) : Prop :=
  ∀ y ∈ K, 0 ≤ l y

structure OBData (A : X →L[ℝ] Y) (b : Y) (K : Set Y) : Prop where
  closed : IsClosed K
  convex : Convex ℝ K
  zero : (0 : Y) ∈ K
  scale : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ K, t • y ∈ K
  pointed : ∀ y ∈ K, -y ∈ K → y = 0
  solid : (interior K).Nonempty
  compact : IsCompact (obstacle A b K)
  obConvex : Convex ℝ (obstacle A b K)
  relative : (intrinsicInterior ℝ (obstacle A b K)).Nonempty

variable {A : X →L[ℝ] Y} {b : Y} {K : Set Y} {p : X} {d : ℝ}

theorem obNonempty (h : OBData A b K) : (obstacle A b K).Nonempty :=
  h.relative.mono intrinsicInterior_subset

-- L525–528, L568. A translated point intersects S precisely when p + t ∈ S.
-- For a compact nonempty obstacle, translationMin proves that the value is attained.
noncomputable def travelCost (p : X) (S : Set X) : ℝ :=
  sInf ((fun t : X => ‖t‖) '' {t | p + t ∈ S})

-- [REPAIR] TYPO_FIX: L562–569, L1045. The appendix takes distance to the complement
-- and an infimum over support planes. Use infimum for (8b) since the complement
-- is open and a least escaping norm need not exist.
noncomputable def signedDistance (p : X) (S : Set X) : ℝ :=
  travelCost p S - travelCost p Sᶜ

-- [REPAIR] TYPO_FIX: L562–569, L1045. A least escaping norm need not exist.
-- The appendix gives distance to the complement and takes an infimum over support
-- planes. Realize that distance using the infimum of escaping translation costs.
-- [REPAIR] SAFE_GENERALIZATION: L462, L569. The extended infimum gives +∞ for
-- an empty escape set and equals the real infimum whenever an escape exists.
noncomputable def escapeCost (p : X) (S : Set X) : EReal :=
  sInf ((fun r : ℝ => (r : EReal)) '' ((fun t : X => ‖t‖) '' {t | p + t ∈ Sᶜ}))

-- [REPAIR] SAFE_GENERALIZATION: L562–569. For the paper's compact obstacles
-- only dimension zero can require the extended value, since then S fills X.
noncomputable def extendedSignedDistance (p : X) (S : Set X) : EReal :=
  (travelCost p S : EReal) - escapeCost p S

-- Theorem 1, L630–639. A dual vector acts by evaluation. Its pullback is l.comp A.
-- [REPAIR] SAFE_GENERALIZATION: L491–492, L518–528, L634. Finite real normed spaces
-- with arbitrary coordinates include every matrix model with its chosen norm.
-- L497–509, L525–528. An arbitrary p includes every position under smooth f, h, ℓ.
-- [REPAIR] SAFE_GENERALIZATION: L462, L562–569, L631. Keep d real. With an escape
-- the extended value equals the ordinary signed distance. In dimension zero no
-- escape exists, so the signed value is −∞ and no unit pullback exists either.
-- [REPAIR] TYPO_FIX: L569, L1045. Take the infimum for escape costs to realize
-- the appendix distance to the complement. The printed minimum need not exist.
def claim_1 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →L[ℝ] Y) (b : Y) (K : Set Y) (p : X) (d : ℝ),
    OBData A b K →
    ((d : EReal) < extendedSignedDistance p (obstacle A b K) ↔
      ∃ l : Y →L[ℝ] ℝ, dualOK K l ∧ d < l (A p - b) ∧ ‖l.comp A‖ = 1)

-- Proposition 1, L582–591, including zero safety margin.
-- [REPAIR] SAFE_GENERALIZATION: L491–492, L518–528, L586. Finite real normed
-- spaces include all matrix models. The ordinary distance also permits dimension zero.
-- L497–509, L525–528. An arbitrary p includes every position under smooth f, h, ℓ.
def claim_2 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →L[ℝ] Y) (b : Y) (K : Set Y) (p : X) (d : ℝ),
    OBData A b K → 0 ≤ d →
    (d < travelCost p (obstacle A b K) ↔
      ∃ l : Y →L[ℝ] ℝ, dualOK K l ∧ d < l (A p - b) ∧ ‖l.comp A‖ ≤ 1)

-- L525–528 and L568–569. Moving the point mass to y requires the translation y − p.
theorem translationNorms {X : Type} [NormedAddCommGroup X] (p : X) (S : Set X) :
    ((fun t : X => ‖t‖) '' {t | p + t ∈ S}) = (dist p ·) '' S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨p + t, ht, ?_⟩
    change dist p (p + t) = ‖t‖
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨y - p, ?_, ?_⟩
    · change p + (y - p) ∈ S
      rwa [add_comm, sub_add_cancel]
    · change ‖y - p‖ = dist p y
      rw [dist_comm, dist_eq_norm]

theorem translationInf {X : Type} [NormedAddCommGroup X] (p : X) (S : Set X)
    (hne : S.Nonempty) :
    IsGLB ((fun t : X => ‖t‖) '' {t | p + t ∈ S}) (Metric.infDist p S) := by
  rw [translationNorms]
  exact Metric.isGLB_infDist hne

theorem translationMin {X : Type} [NormedAddCommGroup X] (p : X) (S : Set X)
    (h : IsCompact S) (hne : S.Nonempty) :
    IsLeast ((fun t : X => ‖t‖) '' {t | p + t ∈ S}) (Metric.infDist p S) := by
  refine ⟨?_, (translationInf p S hne).1⟩
  rw [translationNorms]
  obtain ⟨y, hy, he⟩ := h.exists_infDist_eq_dist hne p
  exact ⟨y, hy, he.symm⟩

theorem obComplNonempty [Nontrivial X] (h : OBData A b K) : (obstacle A b K)ᶜ.Nonempty :=
  Set.nonempty_compl.mpr h.compact.ne_univ

theorem travelCost_eq (h : OBData A b K) (p : X) :
    travelCost p (obstacle A b K) = Metric.infDist p (obstacle A b K) :=
  (translationMin p _ h.compact (obNonempty h)).csInf_eq

theorem signedDistance_eq [Nontrivial X] (h : OBData A b K) (p : X) :
    signedDistance p (obstacle A b K) =
      Metric.infDist p (obstacle A b K) - Metric.infDist p (obstacle A b K)ᶜ := by
  have hne := obComplNonempty h
  have hpen : travelCost p (obstacle A b K)ᶜ = Metric.infDist p (obstacle A b K)ᶜ := by
    apply (translationInf p _ hne).csInf_eq
    rw [translationNorms]
    exact hne.image _
  rw [signedDistance, travelCost_eq h, hpen]

-- With a dual norm at most one the affine score has Lipschitz constant at most one.
theorem scoreChange (l : Y →L[ℝ] ℝ) (hn : ‖l.comp A‖ ≤ 1) (b : Y) (p q : X) :
    l (A p - b) - l (A q - b) ≤ dist p q := by
  rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub, dist_eq_norm]
  have hb := (l.comp A).le_of_opNorm_le hn (p - q)
  rw [one_mul, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

theorem scoreBound (h : OBData A b K) (p : X) (l : Y →L[ℝ] ℝ)
    (hl : dualOK K l) (hn : ‖l.comp A‖ ≤ 1) :
    l (A p - b) ≤ Metric.infDist p (obstacle A b K) := by
  apply (Metric.le_infDist (obNonempty h)).mpr
  intro q hq
  have hq' : l (A q - b) ≤ 0 := by
    rw [← neg_sub b (A q), map_neg]
    exact neg_nonpos.mpr (hl _ hq)
  exact ((le_sub_self_iff _).mpr hq').trans (scoreChange l hn b p q)

-- For a nonnegative threshold, crossing it in ordinary and signed distance is equivalent.
theorem signedNonnegThreshold {Z : Type} [MetricSpace Z] (S : Set Z) (p : Z) (hd : 0 ≤ d) :
    d < Metric.infDist p S - Metric.infDist p Sᶜ ↔ d < Metric.infDist p S := by
  constructor
  · exact fun h => h.trans_le (sub_le_self _ Metric.infDist_nonneg)
  · intro h
    have hp : p ∈ Sᶜ := by
      intro hmem
      rw [Metric.infDist_zero_of_mem hmem] at h
      exact hd.not_gt h
    rwa [Metric.infDist_zero_of_mem hp, sub_zero]

-- For negative thresholds find an actual escape, never a minimizing escape.
theorem nearbyExit [Nontrivial X] (h : OBData A b K) (hd : d < 0)
    (hs : d < Metric.infDist p (obstacle A b K) - Metric.infDist p (obstacle A b K)ᶜ) :
    ∃ q ∈ (obstacle A b K)ᶜ, dist p q < -d := by
  by_cases hp : p ∈ obstacle A b K
  · apply (Metric.infDist_lt_iff (obComplNonempty h)).mp
    rw [Metric.infDist_zero_of_mem hp] at hs
    linarith only [hs]
  · exact ⟨p, hp, by rw [dist_self]; exact neg_pos.mpr hd⟩

-- Maximise the functional on the closed unit ball. Symmetry also bounds its absolute value.
theorem unitSupport [FiniteDimensional ℝ X] (f : X →L[ℝ] ℝ) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ f x = ‖f‖ := by
  have h0 : (0 : X) ∈ Metric.closedBall (0 : X) 1 := Metric.mem_closedBall_self zero_le_one
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : X) 1).exists_isMaxOn
    ⟨0, h0⟩ f.continuous.continuousOn
  have hmax := isMaxOn_iff.mp hm
  have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hb : 0 ≤ f x := by simpa only [map_zero] using hmax 0 h0
  refine ⟨x, hx', le_antisymm ((le_abs_self _).trans ?_) ?_⟩
  · simpa only [Real.norm_eq_abs] using f.unit_le_opNorm x hx'
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hb
    intro y hy
    have hp : y ∈ Metric.closedBall (0 : X) 1 := by simp [Metric.mem_closedBall, hy]
    have hn : -y ∈ Metric.closedBall (0 : X) 1 := by simp [Metric.mem_closedBall, hy]
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hmax y hp⟩
    simpa only [map_neg, neg_neg] using neg_le_neg (hmax (-y) hn)

-- Separate the compact image of the closed ball from the constraint cone.
theorem separateBall [FiniteDimensional ℝ X] (h : OBData A b K)
    (hD : d < Metric.infDist p (obstacle A b K)) :
    ∃ l : Y →L[ℝ] ℝ, dualOK K l ∧ ∀ x ∈ Metric.closedBall p d, 0 < l (A x - b) := by
  let F : X →ᵃ[ℝ] Y := AffineMap.const ℝ X b - A.toLinearMap.toAffineMap
  have hc : Continuous F := continuous_const.sub A.continuous
  have hd : Disjoint (F '' Metric.closedBall p d) K := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hk
    exact Set.disjoint_left.mp (Metric.disjoint_closedBall_of_lt_infDist hD) hx hk
  obtain ⟨l, u, v, hl, huv, hk⟩ := geometric_hahn_banach_compact_closed
    ((convex_closedBall p d).affine_image F) ((isCompact_closedBall p d).image hc)
    h.convex h.closed hd
  have hv : v < 0 := by simpa only [map_zero] using hk 0 h.zero
  refine ⟨l, ?_, ?_⟩
  · intro y hy
    by_contra! hneg
    have ht := h.scale (v / l y) (div_pos_of_neg_of_neg hv hneg).le y hy
    have hlt := hk _ ht
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at hlt
    exact (lt_irrefl v) hlt
  · intro x hx
    have hx' : l (b - A x) < 0 := (hl (F x) ⟨x, hx, rfl⟩).trans (huv.trans hv)
    rw [← neg_sub b (A x), map_neg]
    exact neg_pos.mpr hx'

-- Strict separation on the ball also excludes a zero pullback, even at radius zero.
theorem normalizeBall (h : OBData A b K) (hd : 0 ≤ d) (l : Y →L[ℝ] ℝ)
    (hl : dualOK K l) (hB : ∀ x ∈ Metric.closedBall p d, 0 < l (A x - b))
    (hw : ∃ x : X, ‖x‖ ≤ 1 ∧ (l.comp A) x = ‖l.comp A‖) :
    ∃ u : Y →L[ℝ] ℝ, dualOK K u ∧ d < u (A p - b) ∧ ‖u.comp A‖ = 1 := by
  have hpos : 0 < ‖l.comp A‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    obtain ⟨z, hz⟩ := obNonempty h
    have vanish (y : X) : l (A y) = 0 :=
      congrArg (fun f : X →L[ℝ] ℝ => f y) hzero
    have hp := hB p (Metric.mem_closedBall_self hd)
    have hn := hl (b - A z) hz
    rw [map_sub, vanish] at hp hn
    linarith
  refine ⟨‖l.comp A‖⁻¹ • l, ?_, ?_, ?_⟩
  · intro y hy
    change 0 ≤ ‖l.comp A‖⁻¹ * l y
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (hl y hy)
  · obtain ⟨x, hx, hfx⟩ := hw
    change l (A x) = ‖l.comp A‖ at hfx
    have hm : p - d • x ∈ Metric.closedBall p d := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, sub_sub_cancel,
        norm_smul, Real.norm_of_nonneg hd]
      exact mul_le_of_le_one_right hd hx
    have hb := hB _ hm
    simp only [map_sub, map_smul, smul_eq_mul, hfx] at hb
    change d < ‖l.comp A‖⁻¹ * l (A p - b)
    rw [lt_inv_mul_iff₀' hpos, map_sub]
    linarith
  · rw [ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

-- A step along a norming direction crosses the separating hyperplane strictly.
theorem exitBound (hd : d < 0) (l : Y →L[ℝ] ℝ) (hl : dualOK K l)
    (hval : d < l (A p - b)) (hn : ‖l.comp A‖ = 1)
    (hw : ∃ x : X, ‖x‖ ≤ 1 ∧ (l.comp A) x = ‖l.comp A‖) :
    Metric.infDist p (obstacle A b K)ᶜ < -d := by
  obtain ⟨x, hx, hfx⟩ := hw
  have hx' : l (A x) = 1 := hfx.trans hn
  obtain ⟨t, ht, htd⟩ := exists_between (max_lt (neg_pos.mpr hd) (neg_lt_neg hval))
  obtain ⟨ht0, ht'⟩ := max_lt_iff.mp ht
  have hout : p + t • x ∈ (obstacle A b K)ᶜ := by
    intro hin
    have hnn := hl (b - A (p + t • x)) hin
    rw [map_add, map_smul, map_sub, map_add, map_smul, hx', smul_eq_mul, mul_one] at hnn
    rw [map_sub] at ht'
    linarith only [hnn, ht']
  calc
    _ ≤ dist p (p + t • x) := Metric.infDist_le_dist_of_mem hout
    _ = t * ‖x‖ := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left hx ht0.le
    _ < -d := by rwa [mul_one]

-- Strict separation recovers a certificate even if no optimal multiplier is attained.
theorem positiveCertificate [FiniteDimensional ℝ X] (h : OBData A b K) (hd : 0 ≤ d)
    (hD : d < Metric.infDist p (obstacle A b K)) :
    ∃ l : Y →L[ℝ] ℝ, dualOK K l ∧ d < l (A p - b) ∧ ‖l.comp A‖ = 1 := by
  obtain ⟨l, hl, hB⟩ := separateBall h hD
  exact normalizeBall h hd l hl hB (unitSupport (l.comp A))

theorem signedInNontrivial [FiniteDimensional ℝ X] [Nontrivial X]
    (h : OBData A b K) (p : X) (d : ℝ) :
    d < signedDistance p (obstacle A b K) ↔
      ∃ l : Y →L[ℝ] ℝ, dualOK K l ∧ d < l (A p - b) ∧ ‖l.comp A‖ = 1 := by
  rw [signedDistance_eq h]
  rcases le_or_gt 0 d with hd | hd
  · rw [signedNonnegThreshold _ _ hd]
    constructor
    · exact positiveCertificate h hd
    · rintro ⟨l, hl, hval, hn⟩
      exact hval.trans_le (scoreBound h p l hl hn.le)
  · constructor
    · intro hs
      obtain ⟨q, hq, hnear⟩ := nearbyExit h hd hs
      have hq' : 0 < Metric.infDist q (obstacle A b K) :=
        (h.compact.isClosed.notMem_iff_infDist_pos (obNonempty h)).mp hq
      obtain ⟨l, hl, hval, hn⟩ := positiveCertificate h le_rfl hq'
      refine ⟨l, hl, ?_, hn⟩
      have hchange := scoreChange l hn.le b q p
      rw [dist_comm q p] at hchange
      linarith only [hchange, hval, hnear]
    · rintro ⟨l, hl, hval, hn⟩
      have hpen := exitBound hd l hl hval hn (unitSupport (l.comp A))
      have hnonneg : 0 ≤ Metric.infDist p (obstacle A b K) := Metric.infDist_nonneg
      linarith only [hpen, hnonneg]

-- Casting to the extended reals commutes with this nonempty bounded infimum.
theorem castInfimum (s : Set ℝ) (hne : s.Nonempty) (hb : BddBelow s) :
    sInf ((fun r : ℝ => (r : EReal)) '' s) = ((sInf s : ℝ) : EReal) := by
  refine (isGLB_sInf _).unique ⟨?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hb hr)
  · intro a ha
    cases a with
    | bot => exact bot_le
    | coe x =>
      apply EReal.coe_le_coe_iff.mpr
      apply le_csInf hne
      intro r hr
      exact EReal.coe_le_coe_iff.mp (ha ⟨r, hr, rfl⟩)
    | top =>
      obtain ⟨r, hr⟩ := hne
      exact ((EReal.coe_lt_top r).not_ge (ha ⟨r, hr, rfl⟩)).elim

theorem escapeCost_eq {Z : Type} [NormedAddCommGroup Z] (p : Z) (S : Set Z)
    (hne : Sᶜ.Nonempty) : escapeCost p S = (travelCost p Sᶜ : EReal) := by
  unfold escapeCost travelCost
  apply castInfimum
  · rw [translationNorms]
    exact hne.image _
  · refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact norm_nonneg t

theorem extendedSignedDistance_eq {Z : Type} [NormedAddCommGroup Z] (p : Z) (S : Set Z)
    (hne : Sᶜ.Nonempty) : extendedSignedDistance p S = (signedDistance p S : EReal) := by
  rw [extendedSignedDistance, escapeCost_eq p S hne, signedDistance, EReal.coe_sub]

theorem escapeCost_univ {Z : Type} [NormedAddCommGroup Z] (p : Z) :
    escapeCost p Set.univ = ⊤ := by
  simp [escapeCost]

theorem zeroDimensionObstacle [Subsingleton X] (h : OBData A b K) :
    obstacle A b K = Set.univ := by
  obtain ⟨q, hq⟩ := obNonempty h
  apply Set.eq_univ_of_forall
  intro x
  rwa [Subsingleton.elim x q]

theorem zeroDimensionPullback [Subsingleton X] (A : X →L[ℝ] Y) (l : Y →L[ℝ] ℝ) :
    ‖l.comp A‖ = 0 := by
  have hf : l.comp A = 0 := by
    ext x
    simp [Subsingleton.elim x 0]
  rw [hf, norm_zero]

theorem prove_claim_1 : claim_1 := by
  intro X Y _ _ _ _ _ _ A b K p d h
  rcases subsingleton_or_nontrivial X with hzero | hpos
  · constructor
    · intro hs
      rw [zeroDimensionObstacle h, extendedSignedDistance, escapeCost_univ, EReal.sub_top] at hs
      exact (not_lt_of_ge bot_le hs).elim
    · rintro ⟨l, _, _, hn⟩
      exact (zero_ne_one ((zeroDimensionPullback A l).symm.trans hn)).elim
  · rw [extendedSignedDistance_eq p _ (obComplNonempty h), EReal.coe_lt_coe_iff]
    exact signedInNontrivial h p d

theorem prove_claim_2 : claim_2 := by
  intro X Y _ _ _ _ _ _ A b K p d h hd
  rw [travelCost_eq h]
  constructor
  · intro hD
    obtain ⟨l, hl, hval, hn⟩ := positiveCertificate h hd hD
    exact ⟨l, hl, hval, hn.le⟩
  · rintro ⟨l, hl, hval, hn⟩
    exact hval.trans_le (scoreBound h p l hl hn)

end Audit.A11418
