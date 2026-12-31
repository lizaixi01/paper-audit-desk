import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11421

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

-- S^d is the unit sphere of the ambient Euclidean space of dimension d + 1.
abbrev BSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
noncomputable abbrev BSph (d : ℕ) := Metric.sphere (0 : BSpace d) 1

noncomputable def Bdot {d : ℕ} (x u : BSph d) : ℝ := inner ℝ x.val u.val

-- Lines 694–695, 1016–1027 and 1047. Both claims use only positive integer degrees.
noncomputable def Bact {d : ℕ} (a : ℕ) (u x : BSph d) : ℝ :=
  if a = 0 then (if 0 < Bdot u x then 1 else 0) else (max (Bdot u x) 0) ^ a

theorem Bnorm {d : ℕ} (x : BSph d) : ‖x.val‖ = 1 := by
  simp

theorem Bdot_bound {d : ℕ} (x u : BSph d) : |Bdot x u| ≤ 1 := by
  simpa only [Bdot, Bnorm, one_mul] using abs_real_inner_le_norm x.val u.val

theorem Bdot_cont {d : ℕ} (x : BSph d) : Continuous (Bdot x) := by
  unfold Bdot
  exact continuous_const.inner continuous_subtype_val

theorem Bdot_swap {d : ℕ} (x u : BSph d) : Bdot x u = Bdot u x :=
  real_inner_comm _ _

-- Lines 1301–1302. Normalize the Euclidean surface measure to probability one.
noncomputable def Btau (d : ℕ) : Measure (BSph d) :=
  ((volume : Measure (BSpace d)).toSphere Set.univ)⁻¹ •
    (volume : Measure (BSpace d)).toSphere

instance Btau_prob (d : ℕ) : IsProbabilityMeasure (Btau d) where
  measure_univ := by
    rw [Btau, smul_apply, smul_eq_mul]
    apply ENNReal.inv_mul_cancel
    · exact fun h => (Measure.toSphere_ne_zero _) (Measure.measure_univ_eq_zero.mp h)
    · exact measure_ne_top _ _

theorem Bint_cont {d : ℕ} {f : BSph d → ℝ} (hf : Continuous f) : Integrable f (Btau d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def Bturn {d : ℕ} (T : BSpace d ≃ₗᵢ[ℝ] BSpace d) (u : BSph d) : BSph d :=
  ⟨T u.val, by simpa only [Metric.mem_sphere, dist_zero_right, T.norm_map] using Bnorm u⟩

noncomputable def Bc {d : ℕ} (x : BSph d) : ℝ :=
  ∫ u, (max (Bdot x u) 0) ^ 3 ∂Btau d

-- [REPAIR] Definition disambiguation L1047–1048, L1301–1302, L2695. Use finite signed measures since the two atoms in the proof need not have densities.
-- L789–814 define the signed measure norm and discuss singular optimizers.
def BsignedRep {d : ℕ} (a : ℕ) (g : BSph d → ℝ) (μ : SignedMeasure (BSph d)) : Prop :=
  ∀ x : BSph d,
    Integrable (fun u => Bact a u x) μ.toJordanDecomposition.posPart ∧
    Integrable (fun u => Bact a u x) μ.toJordanDecomposition.negPart ∧
    (∫ u, Bact a u x ∂μ.toJordanDecomposition.posPart) -
      (∫ u, Bact a u x ∂μ.toJordanDecomposition.negPart) = g x

noncomputable def Bgamma1 {d : ℕ} (a : ℕ) (g : BSph d → ℝ) : ℝ≥0∞ :=
  sInf {c | ∃ μ : SignedMeasure (BSph d), BsignedRep a g μ ∧ μ.totalVariation Set.univ = c}

-- L1432, the separate degree-one variation bound. The sphere convention in L2307 has d ≥ 1.
def claim_1 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ v : BSph d, Bgamma1 1 (Bdot v) ≤ 2

theorem Btwo_atoms {d : ℕ} (v : BSph d) :
    ∃ μ : SignedMeasure (BSph d), BsignedRep 1 (Bdot v) μ ∧ μ.totalVariation Set.univ = 2 := by
  have hv : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
  let j : JordanDecomposition (BSph d) :=
    { posPart := Measure.dirac v
      negPart := Measure.dirac (-v)
      mutuallySingular := by
        refine ⟨{-v}, measurableSet_singleton _, ?_, ?_⟩
        · simp [hv]
        · simp }
  refine ⟨j.toSignedMeasure, ?_, ?_⟩
  · intro x
    rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    simp only [j, integral_dirac]
    refine ⟨integrable_dirac (by simp), integrable_dirac (by simp), ?_⟩
    have hneg : Bdot (-v) x = -Bdot v x := by
      unfold Bdot
      exact inner_neg_left _ _
    simp [Bact, hneg]
  · rw [SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    change (Measure.dirac v + Measure.dirac (-v)) Set.univ = 2
    rw [add_apply, measure_univ, measure_univ, one_add_one_eq_two]

theorem prove_claim_1 : claim_1 := by
  intro d _ v
  unfold Bgamma1
  apply sInf_le
  exact Btwo_atoms v

open scoped Pointwise

theorem Bcone_preimage {d : ℕ} (T : BSpace d ≃ₗᵢ[ℝ] BSpace d) (s : Set (BSph d)) :
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (Bturn T ⁻¹' s)) =
      T ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  refine Set.ext fun u => ?_
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r, hr, (Bturn T x).val, ⟨Bturn T x, hx, rfl⟩, (map_smul T r x.val).symm⟩
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, he⟩
    have hi : Bturn T (Bturn T.symm x) = x := Subtype.ext (T.apply_symm_apply x.val)
    refine ⟨r, hr, (Bturn T.symm x).val, ⟨Bturn T.symm x, ?_, rfl⟩, ?_⟩
    · change Bturn T (Bturn T.symm x) ∈ s
      rw [hi]
      exact hx
    · change r • T.symm x.val = u
      apply T.injective
      rw [map_smul, T.apply_symm_apply]
      exact he

theorem Bint_inv {d : ℕ} (T : BSpace d ≃ₗᵢ[ℝ] BSpace d) (f : BSph d → ℝ) :
    (∫ u, f (Bturn T u) ∂Btau d) = ∫ u, f u ∂Btau d := by
  have hi : Isometry (Bturn T) := fun x y => T.edist_map x.val y.val
  have hm : MeasurableEmbedding (Bturn T) := hi.isClosedEmbedding.measurableEmbedding
  have hT : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  have hv : MeasurePreserving (Bturn T) (volume : Measure (BSpace d)).toSphere
      (volume : Measure (BSpace d)).toSphere := by
    refine ⟨hm.measurable, Measure.ext fun s hs => ?_⟩
    rw [hm.map_apply, Measure.toSphere_apply' _ (hm.measurable hs),
      Measure.toSphere_apply' _ hs, Bcone_preimage T s,
      T.measurePreserving.measure_preimage_emb hT]
  exact (hv.smul_measure ((volume : Measure (BSpace d)).toSphere Set.univ)⁻¹).integral_comp hm f

theorem Bdot_same {d : ℕ} (x y : BSph d) (f : ℝ → ℝ) :
    (∫ u, f (Bdot x u) ∂Btau d) = ∫ u, f (Bdot y u) ∂Btau d := by
  let T : BSpace d ≃ₗᵢ[ℝ] BSpace d := (ℝ ∙ (x.val - y.val))ᗮ.reflection
  have hT : T x.val = y.val := Submodule.reflection_sub
    ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere y).symm)
  calc
    _ = ∫ u, f (Bdot y (Bturn T u)) ∂Btau d := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun u => ?_
      apply congrArg f
      change inner ℝ x.val u.val = inner ℝ y.val (T u.val)
      rw [← hT, T.inner_map_map]
    _ = _ := Bint_inv T (fun u => f (Bdot y u))

theorem Bdot_neg {d : ℕ} (x : BSph d) (f : ℝ → ℝ) :
    (∫ u, f (-Bdot x u) ∂Btau d) = ∫ u, f (Bdot x u) ∂Btau d := by
  let T : BSpace d ≃ₗᵢ[ℝ] BSpace d := LinearIsometryEquiv.neg ℝ
  have h := Bint_inv T (fun u => f (Bdot x u))
  change (∫ u : BSph d, f (inner ℝ x.val (-u.val)) ∂Btau d) = _ at h
  simpa only [Bdot, inner_neg_right] using h

noncomputable def Baxis (i : Fin (2 + 1)) : BSph 2 :=
  ⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by
    simp [EuclideanSpace.single])⟩

noncomputable def Be0 : BSph 2 := Baxis 0

theorem Baxis_sq (u : BSph 2) :
    (∑ i : Fin (2 + 1), (Bdot (Baxis i) u) ^ 2) = 1 := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  simp only [Bdot, Baxis, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]

theorem Bsecond (x : BSph 2) :
    (∫ u, (Bdot x u) ^ 2 ∂Btau 2) = 1 / 3 := by
  apply (eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)).mpr
  calc
    (∫ u, (Bdot x u) ^ 2 ∂Btau 2) * 3 =
        ∑ _i : Fin (2 + 1), ∫ u, (Bdot x u) ^ 2 ∂Btau 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num [mul_comm]
    _ = ∑ i : Fin (2 + 1), ∫ u, (Bdot (Baxis i) u) ^ 2 ∂Btau 2 := by
      exact Finset.sum_congr rfl fun i _ => Bdot_same x (Baxis i) (fun t => t ^ 2)
    _ = ∫ u, ∑ i : Fin (2 + 1), (Bdot (Baxis i) u) ^ 2 ∂Btau 2 := by
      exact (integral_finsetSum Finset.univ
        (f := fun (i : Fin (2 + 1)) (u : BSph 2) => (Bdot (Baxis i) u) ^ 2)
        (fun i _ => Bint_cont ((Bdot_cont (Baxis i)).pow 2))).symm
    _ = 1 := integral_eq_const (Filter.Eventually.of_forall Baxis_sq)

theorem Bthird_nonneg_arg (t : ℝ) (h : 0 ≤ t) (hu : t ≤ 1) :
    (2 / 3) * t ^ 2 - 1 / 9 ≤ t ^ 3 := by
  nlinarith only [mul_nonneg h (sq_nonneg (t - 1 / 3)), hu]

theorem Bthird_pointwise (t : ℝ) (ht : |t| ≤ 1) :
    (2 / 3) * t ^ 2 - 1 / 9 ≤ (max t 0) ^ 3 + (max (-t) 0) ^ 3 := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    simpa using Bthird_nonneg_arg t h ((le_abs_self t).trans ht)
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    simpa [neg_sq] using Bthird_nonneg_arg (-t) (neg_nonneg.mpr h) ((neg_le_abs t).trans ht)

theorem Bthird (x : BSph 2) : 1 / 18 ≤ Bc x := by
  have hp : Integrable (fun u => (max (Bdot x u) 0) ^ 3) (Btau 2) :=
    Bint_cont (((Bdot_cont x).max continuous_const).pow 3)
  have hn : Integrable (fun u => (max (-Bdot x u) 0) ^ 3) (Btau 2) :=
    Bint_cont (((Bdot_cont x).neg.max continuous_const).pow 3)
  have hq : Integrable (fun u => (2 / 3 : ℝ) * (Bdot x u) ^ 2) (Btau 2) :=
    (Bint_cont ((Bdot_cont x).pow 2)).const_mul (2 / 3)
  have hk : Integrable (fun _ => (1 / 9 : ℝ)) (Btau 2) := integrable_const _
  have h : (∫ u, (2 / 3) * (Bdot x u) ^ 2 - 1 / 9 ∂Btau 2) ≤
      ∫ u, (max (Bdot x u) 0) ^ 3 + (max (-Bdot x u) 0) ^ 3 ∂Btau 2 := by
    exact integral_mono (hq.sub' hk) (hp.add hn) (fun u => Bthird_pointwise _ (Bdot_bound x u))
  have hk' : (∫ _u : BSph 2, (1 / 9 : ℝ) ∂Btau 2) = 1 / 9 := by simp
  rw [integral_sub hq hk, integral_const_mul, Bsecond x, hk', integral_add hp hn,
    Bdot_neg x (fun t => (max t 0) ^ 3)] at h
  unfold Bc
  linarith only [h]

theorem Bdot_reflect {d : ℕ} (v x u : BSph d) :
    Bdot v (Bturn (ℝ ∙ x.val).reflection u) =
      2 * Bdot x u * Bdot v x - Bdot v u := by
  simp only [Bdot, Bturn, Submodule.reflection_singleton_apply, Bnorm x,
    RCLike.ofReal_one, one_pow, div_one, two_smul ℕ, inner_sub_right,
    inner_add_right, real_inner_smul_right]
  ring

theorem Breflect_kernel {d : ℕ} (v x u : BSph d) :
    Bdot v (Bturn (ℝ ∙ x.val).reflection u) *
        (max (Bdot x (Bturn (ℝ ∙ x.val).reflection u)) 0)^2 =
      (2 * Bdot v x) * (max (Bdot x u) 0)^3 -
        Bdot v u * (max (Bdot x u) 0)^2 := by
  have hxx : Bdot x x = 1 := by
    rw [Bdot, real_inner_self_eq_norm_sq, Bnorm, one_pow]
  have hfix : Bdot x (Bturn (ℝ ∙ x.val).reflection u) = Bdot x u := by
    rw [Bdot_reflect, hxx]
    ring
  rw [hfix, Bdot_reflect]
  rcases le_total (Bdot x u) 0 with h | h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left h]
    ring

theorem Brepr {d : ℕ} (v x : BSph d) :
    (∫ u, Bdot v u * (max (Bdot x u) 0)^2 ∂Btau d) = Bdot v x * Bc x := by
  have hc : Continuous (fun u => max (Bdot x u) 0) :=
    (Bdot_cont x).max continuous_const
  have h₁ : Integrable (fun u => (2 * Bdot v x) * (max (Bdot x u) 0)^3) (Btau d) :=
    Bint_cont (continuous_const.mul (hc.pow 3))
  have h₂ : Integrable (fun u => Bdot v u * (max (Bdot x u) 0)^2) (Btau d) :=
    Bint_cont ((Bdot_cont v).mul (hc.pow 2))
  have heq :
      (∫ u, Bdot v u * (max (Bdot x u) 0)^2 ∂Btau d) =
        (2 * Bdot v x) * Bc x - (∫ u, Bdot v u * (max (Bdot x u) 0)^2 ∂Btau d) := by
    calc
      _ = ∫ u, (2 * Bdot v x) * (max (Bdot x u) 0)^3 -
          Bdot v u * (max (Bdot x u) 0)^2 ∂Btau d :=
        (Bint_inv (ℝ ∙ x.val).reflection
          (fun u => Bdot v u * (max (Bdot x u) 0)^2)).symm.trans
          (integral_congr_ae (Filter.Eventually.of_forall (Breflect_kernel v x)))
      _ = _ := by
        rw [Bc, integral_sub h₁ h₂, integral_const_mul]
  linarith only [heq]

-- [REPAIR] Bound variable typo L1302. Integrate in weight u at fixed x as in L843–852, L1971–1972 and L2400.
def BdensityRep {d : ℕ} (a : ℕ) (g p : BSph d → ℝ) : Prop :=
  MemLp p 2 (Btau d) ∧ ∀ x : BSph d,
    Integrable (fun u => p u * Bact a u x) (Btau d) ∧
    (∫ u, p u * Bact a u x ∂Btau d) = g x

-- Infimum of L² norms. The empty family has value infinity.
noncomputable def Bgamma2 {d : ℕ} (a : ℕ) (g : BSph d → ℝ) : ℝ≥0∞ :=
  sInf {c | ∃ p : BSph d → ℝ, BdensityRep a g p ∧
    ENNReal.ofReal (Real.sqrt (∫ u, (p u)^2 ∂Btau d)) = c}

noncomputable def Bprinted (d a : ℕ) : ℝ :=
  (d : ℝ) / ((d : ℝ) - 1) * (4 * Real.pi / (a : ℝ)) *
    (Real.Gamma ((a : ℝ) / 2 + (d : ℝ) / 2 + 1) /
      (Real.Gamma ((a : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)))

-- [REPAIR] Domain L1432–1434, L2307. The denominator d − 1 requires d ≥ 2 among positive dimensions.
-- [REPAIR] Conservative weakening L1432–1434. Keep the exact gamma₂ equality alone. Its failure suffices even without the inequality or asymptotic claim.
def claim_2 : Prop :=
  ∀ (d a : ℕ), 2 ≤ d → 1 ≤ a → ∀ v : BSph d,
    Bgamma2 a (Bdot v) = ENNReal.ofReal (Bprinted d a)

noncomputable def Bp (v u : BSph 2) : ℝ := Bdot v u / Bc v

theorem Bc_pos (v : BSph 2) : 0 < Bc v :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 18) (Bthird v)

theorem Bp_cont (v : BSph 2) : Continuous (Bp v) :=
  (Bdot_cont v).div_const (Bc v)

theorem Bp_density (v : BSph 2) : BdensityRep 2 (Bdot v) (Bp v) := by
  refine ⟨(memLp_two_iff_integrable_sq (Bp_cont v).aestronglyMeasurable).mpr
    (Bint_cont ((Bp_cont v).pow 2)), ?_⟩
  intro x
  have ha : (fun u => Bact 2 u x) = (fun u => (max (Bdot x u) 0)^2) := by
    funext u
    simp [Bact, Bdot_swap u x]
  constructor
  · have hc : Continuous (fun u => Bact 2 u x) := by
      rw [ha]
      exact ((Bdot_cont x).max continuous_const).pow 2
    exact Bint_cont ((Bp_cont v).mul hc)
  · have hc : Bc x = Bc v := Bdot_same x v (fun t => (max t 0)^3)
    calc
      _ = ∫ u, (Bdot v u * (max (Bdot x u) 0)^2) / Bc v ∂Btau 2 := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun u => ?_
        have h : Bact 2 u x = (max (Bdot x u) 0)^2 := congrFun ha u
        change (Bdot v u / Bc v) * Bact 2 u x = (Bdot v u * (max (Bdot x u) 0)^2) / Bc v
        rw [h, div_mul_eq_mul_div]
      _ = Bdot v x := by
        rw [integral_div, Brepr, hc, mul_div_cancel_right₀ _ (Bc_pos v).ne']

theorem Bp_bound (v u : BSph 2) : |Bp v u| ≤ 18 := by
  rw [Bp, abs_div, abs_of_pos (Bc_pos v), div_le_iff₀ (Bc_pos v)]
  linarith only [Bdot_bound v u, Bthird v]

theorem Bgamma2_bound (v : BSph 2) : Bgamma2 2 (Bdot v) ≤ ENNReal.ofReal 18 := by
  have hp := Bp_density v
  have hi : (∫ u, (Bp v u)^2 ∂Btau 2) ≤ (18 : ℝ)^2 := by
    calc
      _ ≤ ∫ _u : BSph 2, (18 : ℝ)^2 ∂Btau 2 := by
        apply integral_mono hp.1.integrable_sq (integrable_const _)
        intro u
        exact sq_le_sq.mpr (by simpa using Bp_bound v u)
      _ = _ := by simp
  refine le_trans (b := ENNReal.ofReal (Real.sqrt (∫ u, (Bp v u)^2 ∂Btau 2))) ?_
    (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by norm_num, hi⟩))
  unfold Bgamma2
  apply sInf_le
  exact ⟨Bp v, hp, rfl⟩

theorem Bprinted_two : Bprinted 2 2 = 8 * Real.pi := by
  norm_num [Bprinted, Nat.factorial]
  ring

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hv := Bgamma2_bound Be0
  rw [h 2 2 (by norm_num) (by norm_num) Be0, Bprinted_two] at hv
  exact (not_lt_of_ge hv) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
    (by linarith only [Real.pi_gt_three]))

end Audit.A11421
