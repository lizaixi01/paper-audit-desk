import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.InnerProductSpace.Trace

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10803

open scoped RealInnerProductSpace
open Finset

abbrev DVec (p : ℕ) := EuclideanSpace ℝ (Fin p)



noncomputable def dkFrob {p : ℕ} (T : DVec p →L[ℝ] DVec p) : ℝ :=
  Real.sqrt (∑ i, ‖T (EuclideanSpace.basisFun (Fin p) ℝ i)‖ ^ 2)

theorem dkBasis {p : ℕ} (T : DVec p →L[ℝ] DVec p)
    (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (v : OrthonormalBasis (Fin p) ℝ (DVec p)) :
    ∑ j, ‖T (v j)‖ ^ 2 = dkFrob T ^ 2 := by
  unfold dkFrob
  rw [Real.sq_sqrt (by positivity)]
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  calc
    _ = ∑ j, ∑ i, ⟪T (v j), e i⟫ ^ 2 := by simp_rw [e.sum_sq_inner_left]
    _ = ∑ i, ∑ j, ⟪v j, T (e i)⟫ ^ 2 := by simp_rw [hs]; rw [sum_comm]
    _ = ∑ i, ‖T (e i)‖ ^ 2 := by simp_rw [v.sum_sq_inner_right]

theorem dkResidual {p : ℕ} (A B : DVec p →L[ℝ] DVec p)
    (u v : OrthonormalBasis (Fin p) ℝ (DVec p)) (a b : Fin p → ℝ)
    (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hu : ∀ i, A (u i) = a i • u i) (hv : ∀ i, B (v i) = b i • v i)
    (j : Fin p) :
    ∑ i, (b j - a i) ^ 2 * ⟪u i, v j⟫ ^ 2 = ‖(B - A) (v j)‖ ^ 2 := by
  rw [← u.sum_sq_inner_right]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_apply, hv, inner_sub_right, ← hA, hu,
    real_inner_smul_left, real_inner_smul_right, ← sub_mul, mul_pow]

theorem dkEnergy {p : ℕ} (I : Finset (Fin p)) (X : Fin p → ℝ) (c F : ℝ)
    (hx : ∀ j, 0 ≤ X j) (ho : ∀ j, X j ≤ c ^ 2) (hf : ∑ j, X j ≤ F ^ 2) :
    ∑ j ∈ I, X j ≤ min (Real.sqrt I.card * c) F ^ 2 := by
  rcases le_total (Real.sqrt I.card * c) F with h | h
  · rw [min_eq_left h, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _j ∈ I, c ^ 2 := sum_le_sum fun j _ => ho j
      _ = _ := by simp
  · rw [min_eq_right h]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => hx i) hf

theorem dkSpill {p : ℕ} (I : Finset (Fin p)) (a b : Fin p → ℝ)
    (w : Fin p → Fin p → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hc : ∀ j, ∑ i, w i j = 1)
    (E : Fin p → ℝ) (he : ∀ j, ∑ i, (b j - a i) ^ 2 * w i j = E j)
    (g : ℝ) (hg : 0 < g) (hgap : ∀ i ∈ Iᶜ, ∀ j ∈ I, g ≤ |a j - a i|) :
    g ^ 2 * ((I.card : ℝ) - ∑ j ∈ I, ∑ i ∈ I, w i j) ≤
      2 * ((∑ j ∈ I, E j) + ∑ j ∈ I, (b j - a j) ^ 2) := by
  have h : (I.card : ℝ) - ∑ j ∈ I, ∑ i ∈ I, w i j = ∑ j ∈ I, ∑ i ∈ Iᶜ, w i j := by
    rw [sub_eq_iff_eq_add, ← sum_add_distrib]
    simp_rw [sum_compl_add_sum, hc]
    simp
  rw [h, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ Iᶜ, 2 * (((b j - a i) ^ 2 + (b j - a j) ^ 2) * w i j) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hw i j)
      have hsq := pow_le_pow_left₀ hg.le (hgap i hi j hj) 2
      rw [sq_abs] at hsq
      nlinarith only [hsq, sq_nonneg (2 * b j - a i - a j)]
    _ ≤ ∑ i, 2 * (((b j - a i) ^ 2 + (b j - a j) ^ 2) * w i j) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_
      have := hw i j
      positivity
    _ = _ := by
      rw [← mul_sum]
      simp_rw [add_mul]
      rw [sum_add_distrib, he, ← mul_sum, hc, mul_one]


-- [REPAIR] Omit absent neighbors in the minimum to encode infinite endpoint gaps over the reals. With no neighbor the positive-gap test is vacuous and the bound is zero.
noncomputable def dkGap {p : ℕ} (a : Fin p → ℝ) (r s : Fin p) : ℝ :=
  if 0 < r.val then
    let L := a ⟨r.val - 1, by omega⟩ - a r
    if hs : s.val + 1 < p then min L (a s - a ⟨s.val + 1, hs⟩) else L
  else
    if hs : s.val + 1 < p then a s - a ⟨s.val + 1, hs⟩ else 0

theorem dkGap_le {p : ℕ} (a : Fin p → ℝ) (ha : Antitone a)
    (r s i j : Fin p) (hi : i ∈ (Icc r s)ᶜ) (hj : j ∈ Icc r s) :
    dkGap a r s ≤ |a j - a i| := by
  obtain ⟨hr, hs⟩ := mem_Icc.mp hj
  have h := mem_compl.mp hi
  rw [mem_Icc] at h
  by_cases hir : i < r
  · let k : Fin p := ⟨r.val - 1, by omega⟩
    have hk : i ≤ k := by
      change i.val ≤ r.val - 1
      omega
    rw [abs_sub_comm]
    refine le_trans ?_ ((sub_le_sub (ha hk) (ha hr)).trans (le_abs_self _))
    rw [dkGap, ite_eq_left (by omega : 0 < r.val)]
    dsimp only [k]
    split
    · exact min_le_left _ _
    · exact le_rfl
  · have hi' : s < i := by omega
    have ht : s.val + 1 < p := by omega
    let k : Fin p := ⟨s.val + 1, ht⟩
    have hk : k ≤ i := by
      change s.val + 1 ≤ i.val
      exact hi'
    refine le_trans ?_ ((sub_le_sub (ha hs) (ha hk)).trans (le_abs_self _))
    unfold dkGap
    split
    · exact min_le_right _ _
    · exact le_rfl

theorem dkRadius {p : ℕ} (a b : Fin p → ℝ) (ha : Antitone a)
    (w : Fin p → Fin p → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hc : ∀ j, ∑ i, w i j = 1)
    (E : Fin p → ℝ) (he : ∀ j, ∑ i, (b j - a i) ^ 2 * w i j = E j)
    (r s : Fin p) (hg : (Icc r s)ᶜ.Nonempty → 0 < dkGap a r s) (m : ℝ) (hm : 0 ≤ m)
    (hE : ∑ j ∈ Icc r s, E j ≤ m ^ 2)
    (hL : ∑ j ∈ Icc r s, (b j - a j) ^ 2 ≤ m ^ 2) :
    Real.sqrt (((Icc r s).card : ℝ) - ∑ j ∈ Icc r s, ∑ i ∈ Icc r s, w i j) ≤
      if (Icc r s)ᶜ.Nonempty then 2 * m / dkGap a r s else 0 := by
  split
  · rename_i h
    have hsp := dkSpill (Icc r s) a b w hw hc E he _ (hg h)
      (fun i hi j hj => dkGap_le a ha r s i j hi hj)
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg (by positivity) (hg h).le, ?_⟩
    rw [div_pow, le_div_iff₀ (pow_pos (hg h) 2), mul_comm]
    exact hsp.trans (by linarith only [hE, hL])
  · rename_i h
    have heq : Icc r s = univ := by
      exact eq_univ_of_forall fun i => Classical.byContradiction fun hi => h ⟨i, mem_compl.mpr hi⟩
    rw [heq]
    simp [hc]

theorem dkToCols {p : ℕ} (I : Finset (Fin p))
    (u v : OrthonormalBasis (Fin p) ℝ (DVec p))
    (U V : I → DVec p) (hu : ∀ i : I, u i = U i) (hv : ∀ i : I, v i = V i) :
    (∑ j : I, ∑ i : I, ⟪U i, V j⟫ ^ 2) = ∑ j ∈ I, ∑ i ∈ I, ⟪u i, v j⟫ ^ 2 := by
  simp_rw [← hu, ← hv]
  rw [← sum_coe_sort I (fun j => ∑ i ∈ I, ⟪u i, v j⟫ ^ 2)]
  exact sum_congr rfl fun j _ => sum_coe_sort I (fun i => ⟪u i, v j⟫ ^ 2)



theorem dkDim (p : ℕ) : Module.finrank ℝ (DVec p) = p := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

noncomputable def dkLin {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    DVec p →L[ℝ] DVec p := M.toEuclideanLin.toContinuousLinearMap

theorem dkSymm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (h : M.IsSymm) :
    (dkLin M).toLinearMap.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr h)

theorem dkReflect {p : ℕ} (A : DVec p →L[ℝ] DVec p)
    (hA : A.toLinearMap.IsSymmetric) (d : DVec p) (a : ℝ) (hd : A d = a • d)
    (x : DVec p) : A ((ℝ ∙ d)ᗮ.reflection x) = (ℝ ∙ d)ᗮ.reflection (A x) := by
  have h : ⟪d, A x⟫ = a * ⟪d, x⟫ := by
    change ⟪d, A.toLinearMap x⟫ = _
    rw [← hA]
    change ⟪A d, x⟫ = _
    rw [hd, real_inner_smul_left]
  simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    map_neg, map_sub, map_nsmul, map_smul, hd, h]
  rw [smul_smul, mul_div_assoc, mul_comm (_ / _) a]

-- Successive reflections inside eigenspaces preserve previously prescribed columns, even at ties.
theorem dkExtend {p : ℕ} (A : DVec p →L[ℝ] DVec p) (hA : A.toLinearMap.IsSymmetric)
    (I : Finset (Fin p)) (U : I → DVec p) (hU : Orthonormal ℝ U)
    (he : ∀ i : I, A (U i) = hA.eigenvalues (dkDim p) i • U i) :
    ∃ u : OrthonormalBasis (Fin p) ℝ (DVec p),
      (∀ i, A (u i) = hA.eigenvalues (dkDim p) i • u i) ∧ ∀ i : I, u i = U i := by
  let a := hA.eigenvalues (dkDim p)
  suffices ∀ J : Finset I, ∃ z : OrthonormalBasis (Fin p) ℝ (DVec p),
      (∀ i, A (z i) = a i • z i) ∧ ∀ i ∈ J, z i = U i by
    obtain ⟨z, hz, hw⟩ := this univ
    exact ⟨z, hz, fun i => hw i (mem_univ _)⟩
  intro J
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨hA.eigenvectorBasis (dkDim p), ?_, by simp⟩
    intro i
    exact hA.apply_eigenvectorBasis (dkDim p) i
  | @insert i J hi ih =>
    obtain ⟨z, hz, hw⟩ := ih
    let d := z i - U i
    have hd : A d = a i • d := by
      dsimp only [d]
      rw [map_sub, hz, he, smul_sub]
    let R := (ℝ ∙ d)ᗮ.reflection
    refine ⟨z.map R, ?_, ?_⟩
    · intro j
      rw [OrthonormalBasis.map_apply, dkReflect A hA d _ hd, hz, map_smul]
    · intro j hj
      rw [OrthonormalBasis.map_apply]
      rcases mem_insert.mp hj with rfl | hj
      · exact Submodule.reflection_sub ((z.norm_eq_one _).trans (hU.norm_eq_one _).symm)
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        apply Eq.trans _ (hw j hj)
        apply Submodule.reflection_mem_subspace_eq_self
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        dsimp only [d]
        rw [inner_sub_left, z.inner_eq_zero hij', hw j hj, hU.2 hij, sub_self]



theorem dkHoffman {p : ℕ} (a b : Fin p → ℝ) (ha : Antitone a) (hb : Antitone b)
    (w : Fin p → Fin p → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j = 1) :
    ∑ j, (b j - a j)^2 ≤ ∑ j, ∑ i, (b j - a i)^2 * w i j := by
  let L (M : Matrix (Fin p) (Fin p) ℝ) := ∑ j, ∑ i, (b j - a i)^2 * M i j
  have hL : IsLinearMap ℝ L := by
    constructor
    · intro X Y
      simp [L, mul_add, sum_add_distrib]
    · intro c X
      simp [L, mul_sum, mul_left_comm]
  have hM : Matrix.of w ∈ doublyStochastic ℝ (Fin p) :=
    mem_doublyStochastic_iff_sum.mpr ⟨hw, hr, hc⟩
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hM
  refine convexHull_min ?_ (convex_halfSpace_ge hL (∑ j, (b j - a j)^2)) hM
  rintro _ ⟨σ, rfl⟩
  change ∑ j, (b j - a j)^2 ≤ ∑ j, ∑ i, (b j - a i)^2 * σ.permMatrix ℝ i j
  rw [sum_comm]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [(hb.monovary ha).sum_comp_perm_mul_le_sum_mul (σ := σ),
    Equiv.sum_comp σ (fun i => b i ^ 2)]



theorem dkATrace {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E (A.adjoint ∘ₗ T) = ∑ i, ⟪A (b i), T (b i)⟫ := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]

theorem dkAPolar {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →ₗ[ℝ] E) (hT : ∀ x, ‖x‖ = 1 → ‖T x‖ ^ 2 ≤ ‖T x‖) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∑ i, ‖T (b i)‖ ^ 2 ≤ ∑ i, ⟪Q (b i), T (b i)⟫ := by
  let h := T.isSymmetric_adjoint_comp_self
  let e := h.eigenvectorBasis rfl
  let s := {i | T (e i) ≠ 0}
  let w := fun i => ‖T (e i)‖⁻¹ • T (e i)
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    constructor
    · intro i
      exact norm_smul_inv_norm (show T (e i) ≠ 0 from i.property)
    · intro i j hij
      have hz : ⟪T (e i), T (e j)⟫ = 0 := by
        rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
          h.apply_eigenvectorBasis rfl j, inner_smul_right,
          e.inner_eq_zero (show i.val ≠ j.val from fun he => hij (Subtype.ext he)), mul_zero]
      change ⟪‖T (e i)‖⁻¹ • T (e i), ‖T (e j)‖⁻¹ • T (e j)⟫ = 0
      rw [real_inner_smul_left, inner_smul_right, hz, mul_zero, mul_zero]
  obtain ⟨f, hf⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let Q := e.equiv f (Equiv.refl _)
  refine ⟨Q, ?_⟩
  have hq : ∀ i, ⟪Q (e i), T (e i)⟫ = ‖T (e i)‖ := by
    intro i
    by_cases hi : T (e i) = 0
    · simp [hi]
    change ⟪e.equiv f (Equiv.refl _) (e i), T (e i)⟫ = _
    rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hf i hi]
    dsimp only [w]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi), one_mul]
  have hle : LinearMap.trace ℝ E (T.adjoint ∘ₗ T) ≤
      LinearMap.trace ℝ E (Q.toLinearEquiv.toLinearMap.adjoint ∘ₗ T) := by
    rw [dkATrace e, dkATrace e]
    refine sum_le_sum fun i _ => ?_
    change ⟪T (e i), T (e i)⟫ ≤ ⟪Q (e i), T (e i)⟫
    rw [hq, real_inner_self_eq_norm_sq]
    exact hT _ (e.norm_eq_one i)
  rw [dkATrace b, dkATrace b] at hle
  simp only [real_inner_self_eq_norm_sq] at hle
  exact hle

theorem dkAEmbed {p : ℕ} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (u : ι → DVec p) (hu : Orthonormal ℝ u) :
    ∃ U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] DVec p, ∀ i, U (b i) = u i := by
  let A := b.toBasis.constr ℝ u
  have ha : A ∘ b.toBasis = u := funext (b.toBasis.constr_basis ℝ u)
  exact ⟨A.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (ha.symm ▸ hu),
    b.toBasis.constr_basis ℝ u⟩

theorem dkAlign {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (u v : ι → DVec p) (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    ∃ O : Matrix ι ι ℝ, O.transpose * O = 1 ∧
      ∑ j, ‖(∑ i, O i j • v i) - u j‖ ^ 2 ≤
        2 * ((Fintype.card ι : ℝ) - ∑ j, ∑ i, ⟪u i, v j⟫ ^ 2) := by
  let b := EuclideanSpace.basisFun ι ℝ
  obtain ⟨U, hU⟩ := dkAEmbed b u hu
  obtain ⟨V, hV⟩ := dkAEmbed b v hv
  let T := V.toLinearMap.adjoint ∘ₗ U.toLinearMap
  have hinner : ∀ x y, ⟪x, T y⟫ = ⟪V x, U y⟫ :=
    fun x y => LinearMap.adjoint_inner_right V.toLinearMap x (U y)
  have hT : ∀ x, ‖x‖ = 1 → ‖T x‖ ^ 2 ≤ ‖T x‖ := by
    intro x hx
    rw [← real_inner_self_eq_norm_sq, hinner]
    simpa only [V.norm_map, U.norm_map, hx, mul_one] using real_inner_le_norm (V (T x)) (U x)
  obtain ⟨Q, hQ⟩ := dkAPolar b T hT
  let O := b.toBasis.toMatrix (b.map Q)
  refine ⟨O, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      b.toMatrix_orthonormalBasis_conjTranspose_mul_self (b.map Q)
  have hcol (j : ι) : ∑ i, O i j • v i = V (Q (b j)) := by
    have he := congrArg V (b.sum_repr (Q (b j)))
    rw [map_sum] at he
    simpa only [O, Module.Basis.toMatrix_apply, OrthonormalBasis.map_apply,
      b.coe_toBasis_repr_apply, map_smul, hV] using he
  have hsum : ∑ i, ‖T (b i)‖ ^ 2 = ∑ j, ∑ i, ⟪u i, v j⟫ ^ 2 := by
    rw [sum_comm (f := fun j i => ⟪u i, v j⟫ ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    rw [← b.sum_sq_inner_right]
    refine sum_congr rfl fun j _ => ?_
    rw [hinner, hV, hU, real_inner_comm]
  rw [hsum] at hQ
  simp only [hinner, hU] at hQ
  simp only [hcol, norm_sub_sq_real, V.norm_map, Q.norm_map, b.norm_eq_one, hu.norm_eq_one,
    one_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  linarith only [hQ]


theorem dkWQuad {p : ℕ} (A : DVec p →L[ℝ] DVec p)
    (u : OrthonormalBasis (Fin p) ℝ (DVec p)) (a : Fin p → ℝ)
    (hu : ∀ i, A (u i) = a i • u i) (x : DVec p) :
    ⟪A x, x⟫ = ∑ i, a i * ⟪u i, x⟫ ^ 2 := by
  have h : A x = ∑ i, ⟪u i, x⟫ • (a i • u i) := by
    simpa only [map_sum, map_smul, hu] using congrArg A (u.sum_repr' x).symm
  rw [h, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left]
  ring

theorem dkWUpper {p : ℕ} (A B : DVec p →L[ℝ] DVec p)
    (u v : OrthonormalBasis (Fin p) ℝ (DVec p)) (a b : Fin p → ℝ)
    (ha : Antitone a) (hb : Antitone b)
    (hu : ∀ i, A (u i) = a i • u i) (hv : ∀ i, B (v i) = b i • v i)
    (j : Fin p) : b j - a j ≤ ‖B - A‖ := by
  let w : {i : Fin p // i ≠ j} → DVec p := fun i => if i.val < j then u i else v i
  let K := Submodule.span ℝ (Set.range w)
  have hK : Kᗮ ≠ ⊥ := by
    intro h
    have hl := finrank_le_of_span_eq_top (v := w) (Submodule.orthogonal_eq_bot_iff.mp h)
    rw [finrank_euclideanSpace] at hl
    exact (Fintype.card_subtype_lt (p := fun i => i ≠ j) (x := j) (not_not.mpr rfl)).not_ge hl
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hw (i : {i : Fin p // i ≠ j}) : ⟪w i, x⟫ = 0 :=
    (K.mem_orthogonal x).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
  have hA : ⟪A x, x⟫ ≤ a j * ‖x‖ ^ 2 := by
    rw [dkWQuad A u a hu, ← u.sum_sq_inner_right x, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases lt_or_ge i j with hij | hij
    · have hz : ⟪u i, x⟫ = 0 := by simpa only [w, ite_eq_left hij] using hw ⟨i, hij.ne⟩
      simp [hz]
    · exact mul_le_mul_of_nonneg_right (ha hij) (sq_nonneg _)
  have hB : b j * ‖x‖ ^ 2 ≤ ⟪B x, x⟫ := by
    rw [dkWQuad B v b hv, ← v.sum_sq_inner_right x, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases le_or_gt i j with hij | hij
    · exact mul_le_mul_of_nonneg_right (hb hij) (sq_nonneg _)
    · have hz : ⟪v i, x⟫ = 0 := by simpa only [w, ite_eq_right hij.not_gt] using hw ⟨i, hij.ne'⟩
      simp [hz]
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx0) 2)
  calc
    (b j - a j) * ‖x‖ ^ 2 ≤ ⟪(B - A) x, x⟫ := by
      rw [sub_mul, sub_apply, inner_sub_left]
      exact sub_le_sub hB hA
    _ ≤ ‖(B - A) x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ (‖B - A‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right ((B - A).le_opNorm x) (norm_nonneg _)
    _ = ‖B - A‖ * ‖x‖ ^ 2 := by rw [mul_assoc, sq]

theorem dkWeyl {p : ℕ} (A B : DVec p →L[ℝ] DVec p)
    (u v : OrthonormalBasis (Fin p) ℝ (DVec p)) (a b : Fin p → ℝ)
    (ha : Antitone a) (hb : Antitone b)
    (hu : ∀ i, A (u i) = a i • u i) (hv : ∀ i, B (v i) = b i • v i)
    (j : Fin p) : |b j - a j| ≤ ‖B - A‖ := by
  refine abs_le.mpr ⟨?_, dkWUpper A B u v a b ha hb hu hv j⟩
  rw [neg_le, neg_sub, norm_sub_rev]
  exact dkWUpper B A v u b a hb ha hv hu j


theorem dkOrdered {p : ℕ} (A B : DVec p →L[ℝ] DVec p)
    (u v : OrthonormalBasis (Fin p) ℝ (DVec p)) (a b : Fin p → ℝ)
    (ha : Antitone a) (hb : Antitone b)
    (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hu : ∀ i, A (u i) = a i • u i) (hv : ∀ i, B (v i) = b i • v i)
    (r s : Fin p) (hg : (Icc r s)ᶜ.Nonempty → 0 < dkGap a r s) :
    Real.sqrt (((Icc r s).card : ℝ) - ∑ j ∈ Icc r s, ∑ i ∈ Icc r s, ⟪u i, v j⟫ ^ 2) ≤
      if (Icc r s)ᶜ.Nonempty then
        2 * min (Real.sqrt (Icc r s).card * ‖B - A‖) (dkFrob (B - A)) / dkGap a r s
      else 0 := by
  let w := fun i j => ⟪u i, v j⟫ ^ 2
  let E := fun j => ‖(B - A) (v j)‖ ^ 2
  have hw (i j : Fin p) : 0 ≤ w i j := sq_nonneg _
  have hr (i : Fin p) : ∑ j, w i j = 1 := by
    simp only [w, v.sum_sq_inner_left, u.norm_eq_one, one_pow]
  have hc (j : Fin p) : ∑ i, w i j = 1 := by
    simp only [w, u.sum_sq_inner_right, v.norm_eq_one, one_pow]
  have he (j : Fin p) : ∑ i, (b j - a i) ^ 2 * w i j = E j :=
    dkResidual A B u v a b hA hu hv j
  have hf : ∑ j, E j = dkFrob (B - A) ^ 2 := by
    refine dkBasis (B - A) ?_ v
    intro x y
    rw [sub_apply, sub_apply, inner_sub_left, inner_sub_right, hB, hA]
  refine dkRadius a b ha w hw hc E he r s hg _ ?_ ?_ ?_
  · exact le_min (by positivity) (Real.sqrt_nonneg _)
  · refine dkEnergy _ _ _ _ (fun j => sq_nonneg _) ?_ hf.le
    intro j
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [v.norm_eq_one, mul_one] using (B - A).le_opNorm (v j)
  · refine dkEnergy _ _ _ _ (fun j => sq_nonneg _) ?_ ?_
    · intro j
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (dkWeyl A B u v a b ha hb hu hv j) 2
    · apply (dkHoffman a b ha hb w hw hr hc).trans
      simp_rw [he]
      exact hf.le


-- Theorem 2, arXiv:1405.0680v1. Fin p uses zero-based indices, I is the block of d columns.
-- Line 221 expresses the Frobenius norm of the principal sines by the squared cross-Gram entries.
-- Each matrix acts on Euclidean space; dkFrob is the root sum of squared standard column lengths.
def claim_1 : Prop :=
  ∀ (p : ℕ) (M N : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm) (hN : N.IsSymm)
    (r s : Fin p), r ≤ s →
    let A := dkLin M
    let B := dkLin N
    let a := (dkSymm hM).eigenvalues (dkDim p)
    let b := (dkSymm hN).eigenvalues (dkDim p)
    let I := Icc r s
    (Iᶜ.Nonempty → 0 < dkGap a r s) →
    ∀ U V : I → DVec p, Orthonormal ℝ U → Orthonormal ℝ V →
      (∀ i : I, A (U i) = a i • U i) → (∀ i : I, B (V i) = b i • V i) →
      let m := min (Real.sqrt I.card * ‖B - A‖) (dkFrob (B - A))
      let R := if Iᶜ.Nonempty then 2 * m / dkGap a r s else 0
      Real.sqrt ((I.card : ℝ) - ∑ j : I, ∑ i : I, ⟪U i, V j⟫ ^ 2) ≤ R ∧
      ∃ O : Matrix I I ℝ, O.transpose * O = 1 ∧
        Real.sqrt (∑ j : I, ‖(∑ i : I, O i j • V i) - U j‖ ^ 2) ≤ Real.sqrt 2 * R

theorem prove_claim_1 : claim_1 := by
  intro p M N hM hN r s _hrs A B a b I hg U V hU hV heU heV m R
  have hA := dkSymm hM
  have hB := dkSymm hN
  obtain ⟨u, hu, hu'⟩ := dkExtend A hA I U hU heU
  obtain ⟨v, hv, hv'⟩ := dkExtend B hB I V hV heV
  have hsin : Real.sqrt ((I.card : ℝ) - ∑ j : I, ∑ i : I, ⟪U i, V j⟫ ^ 2) ≤ R := by
    rw [dkToCols I u v U V hu' hv']
    exact dkOrdered A B u v a b (hA.eigenvalues_antitone (dkDim p))
      (hB.eigenvalues_antitone (dkDim p)) hA hB hu hv r s hg
  obtain ⟨O, hO, hd⟩ := dkAlign U V hU hV
  refine ⟨hsin, O, hO, ?_⟩
  rw [Fintype.card_coe] at hd
  apply le_trans (Real.sqrt_le_sqrt hd)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _)

end Audit.A10803
