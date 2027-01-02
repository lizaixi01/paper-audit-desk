import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11509

open Filter Set
open scoped Topology RealInnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type} [Fintype ι] {G : Type} [AddCommGroup G] [Module ℝ G]

-- L1714-1750. Use the paper's split coordinates from (13).
-- E is coefficient space, F response space; X is the full tilde design.
-- D lists all inequality rows. L lists linear equality constraints.
def hqFeas (D : E →ₗ[ℝ] (ι → ℝ)) (L : E →ₗ[ℝ] G) (x : E) : Prop :=
  (∀ i, 0 ≤ D x i) ∧ L x = 0
noncomputable def hqCost (X : E →ₗ[ℝ] F) (w : E) (y : F) (x : E) : ℝ :=
  ‖y - X x‖^2 / 2 + ⟪w, x⟫
def hqMin (X : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] (ι → ℝ)) (L : E →ₗ[ℝ] G)
    (w : E) (y : F) (x : E) : Prop :=
  hqFeas D L x ∧ ∀ z, hqFeas D L z → hqCost X w y x ≤ hqCost X w y z
def hqActive (D : E →ₗ[ℝ] (ι → ℝ)) (x : E) : Set ι := {i | 0 < D x i}
-- Intersection of ker L with the kernel of precisely the inactive rows.
def hqFace (D : E →ₗ[ℝ] (ι → ℝ)) (L : E →ₗ[ℝ] G) (x : E) : Submodule ℝ E where
  carrier := {z | L z = 0 ∧ ∀ i, i ∉ hqActive D x → D z i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    refine ⟨by rw [map_add, hu, hv, add_zero], fun i hi => ?_⟩
    simp [hu' i hi, hv' i hi]
  smul_mem' := by
    rintro t u ⟨hu,hu'⟩
    refine ⟨by rw [map_smul, hu, smul_zero], fun i hi => ?_⟩
    simp [hu' i hi]
noncomputable def hqP (S : Submodule ℝ E) : E →ₗ[ℝ] E := S.starProjection.toLinearMap

-- Project onto the image, invert the induced isomorphism, then take the
-- unique representative orthogonal to the kernel (Moore–Penrose inverse).
noncomputable def hqPinv (A : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  (A.kerᗮ).subtype ∘ₗ
    (A.ker.quotientEquivOfIsCompl A.kerᗮ A.ker.isCompl_orthogonal).toLinearMap ∘ₗ
    A.quotKerEquivRange.symm.toLinearMap ∘ₗ
    A.range.orthogonalProjectionOnto.toLinearMap

omit [FiniteDimensional ℝ F] in
lemma hqPinv_mem (A : E →ₗ[ℝ] F) (y : F) :
    hqPinv A y ∈ A.kerᗮ :=
  (A.ker.quotientEquivOfIsCompl A.kerᗮ A.ker.isCompl_orthogonal
    (A.quotKerEquivRange.symm (A.range.orthogonalProjectionOnto y))).property

omit [FiniteDimensional ℝ F] in
lemma hqApplyPinv (A : E →ₗ[ℝ] F) (y : F) :
    A (hqPinv A y) = A.range.starProjection y := by
  let z := A.range.orthogonalProjectionOnto y
  change A ↑(A.ker.quotientEquivOfIsCompl A.kerᗮ A.ker.isCompl_orthogonal
    (A.quotKerEquivRange.symm z)) = (z : F)
  rw [← A.quotKerEquivRange_apply_mk,
      Submodule.mk_quotientEquivOfIsCompl_apply, LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ F] in
lemma hqPinvApply (A : E →ₗ[ℝ] F) (x : E) :
    hqPinv A (A x) = (A.kerᗮ).starProjection x := by
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal (hqPinv_mem A (A x)) ?_
  rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, map_sub, hqApplyPinv,
      Submodule.starProjection_eq_self_iff.mpr (show A x ∈ A.range from ⟨x, rfl⟩),
      sub_self]

-- Only the component of w in the image of Aᵀ enters the fitted value.
lemma hqPinvFit (A : E →ₗ[ℝ] F) (x w : E) (y : F)
    (hn : w - A.adjoint (y - A x) ∈ A.adjoint.rangeᗮ) :
    A (hqPinv A (y - hqPinv A.adjoint w)) = A x := by
  have hp : A.adjoint.range.starProjection w = A.adjoint (y - A x) :=
    Submodule.eq_starProjection_of_mem_orthogonal ⟨y - A x, rfl⟩ hn
  rw [hqApplyPinv]
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨x, rfl⟩ ?_
  rw [A.orthogonal_range, LinearMap.mem_ker,
      show y - hqPinv A.adjoint w - A x = y - A x - hqPinv A.adjoint w by abel,
      map_sub, hqApplyPinv, hp, sub_self]

lemma hqProjected (X : E →ₗ[ℝ] F) (S : Submodule ℝ E) (x w : E) (y : F)
    (hx : x ∈ S) (h : ∀ v ∈ S, ⟪y - X x, X v⟫ = ⟪w, v⟫) :
    ∃ b ∈ X.ker ⊓ S, x = hqPinv (X.comp (hqP S))
      (y - hqPinv ((hqP S).comp X.adjoint) w) + b := by
  let A := X.comp (hqP S)
  have hP : (hqP S).adjoint = hqP S := S.starProjection_isSymmetric.adjoint_eq
  have hA : A.adjoint = (hqP S).comp X.adjoint := by
    unfold A
    rw [LinearMap.adjoint_comp, hP]
  have hsub : A.adjoint.range ≤ S := by
    rw [hA]
    rintro _ ⟨v, rfl⟩
    exact S.starProjection_apply_mem (X.adjoint v)
  have hfix (v : E) (hv : v ∈ S) : A v = X v :=
    congrArg X (Submodule.starProjection_eq_self_iff.mpr hv)
  have hn : w - A.adjoint (y - A x) ∈ Sᗮ := by
    apply (Submodule.mem_orthogonal' S _).mpr
    intro v hv
    rw [inner_sub_left, LinearMap.adjoint_inner_left, hfix x hx, hfix v hv,
        h v hv, sub_self]
  let c := hqPinv A (y - hqPinv A.adjoint w)
  have hc : c ∈ S := by
    apply hsub
    rw [← A.orthogonal_ker]
    exact hqPinv_mem A _
  have he : A c = A x := hqPinvFit A x w y (Submodule.orthogonal_le hsub hn)
  rw [hfix c hc, hfix x hx] at he
  refine ⟨x - c, ⟨?_, S.sub_mem hx hc⟩, ?_⟩
  · change x - c ∈ X.ker
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  · rw [← hA]
    change x = c + (x - c)
    abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma hqOptimal {X : E →ₗ[ℝ] F} {D : E →ₗ[ℝ] (ι → ℝ)} {L : E →ₗ[ℝ] G}
    {w x : E} {y : F} (hx : hqMin X D L w y x) (v : E) (hv : v ∈ hqFace D L x) :
    ⟪y - X x, X v⟫ = ⟪w, v⟫ := by
  have hrows : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 ≤ D (x + t • v) i := by
    refine eventually_all.mpr fun i => ?_
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ hqActive D x
    · have hpos : 0 < D x i := hi
      have hc : ContinuousAt (fun t : ℝ => D x i + t * D v i) 0 := by fun_prop
      have ht : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D x i + t * D v i :=
        continuousAt_const.eventually_lt hc (by simpa using hpos)
      exact ht.mono fun _ h => h.le
    · exact Eventually.of_forall fun t => by simpa [hv.2 i hi] using hx.1.1 i
  let p : ℝ → ℝ := fun t =>
    t * (t * (‖X v‖ ^ 2 / 2) + (⟪w, v⟫ - ⟪y - X x, X v⟫)) + hqCost X w y x
  have hline (t : ℝ) : hqCost X w y (x + t • v) = p t := by
    dsimp only [p, hqCost]
    rw [map_add, map_smul, ← sub_sub, norm_sub_sq_real (y - X x) (t • X v),
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inner_add_right, real_inner_smul_right]
    ring
  have hmin : IsLocalMin p 0 := by
    refine hrows.mono fun t ht => ?_
    rw [← hline, ← hline, zero_smul, add_zero]
    exact hx.2 _ ⟨ht, by rw [map_add, map_smul, hx.1.2, hv.1, smul_zero, add_zero]⟩
  have hd : HasDerivAt (fun t : ℝ =>
      t * (‖X v‖ ^ 2 / 2) + (⟪w, v⟫ - ⟪y - X x, X v⟫)) (‖X v‖ ^ 2 / 2) 0 :=
    (hasDerivAt_mul_const _).add_const _
  have hz := hmin.hasDerivAt_eq_zero (((hasDerivAt_id' (0 : ℝ)).mul hd).add_const
    (hqCost X w y x))
  symm
  simpa only [one_mul, zero_mul, zero_add, add_zero, sub_eq_zero] using hz

-- L508-517 and (5): centered data, with the free intercept profiled out.
-- U and Z denote the given main-effect and centered interaction columns.
abbrev HxV (p : ℕ) := Fin p → ℝ
abbrev HxM (p : ℕ) := Fin p → HxV p
abbrev HxI (p : ℕ) := Bool × (Fin p ⊕ (Fin p × Fin p))
abbrev HxC (p : ℕ) := EuclideanSpace ℝ (HxI p)
abbrev HxJ (p : ℕ) := HxI p ⊕ Fin p
abbrev HxK (p : ℕ) := (Fin p × Fin p → ℝ) × (Bool × Fin p → ℝ)
variable {p : ℕ}

def hxFeas (a b : HxV p) (T : HxM p) : Prop :=
  (∀ j, 0 ≤ a j ∧ 0 ≤ b j ∧ T j j = 0 ∧ (∑ k, |T j k|) ≤ a j + b j) ∧
  ∀ j k, T j k = T k j
noncomputable def hxFit (U : Fin p → F) (Z : Fin p → Fin p → F)
    (a b : HxV p) (T : HxM p) : F :=
  (∑ j, (a j - b j) • U j) + ∑ j, ∑ k, (T j k / 2) • Z j k
noncomputable def hxCost (U : Fin p → F) (Z : Fin p → Fin p → F)
    (l : ℝ) (y : F) (a b : HxV p) (T : HxM p) : ℝ :=
  ‖y - hxFit U Z a b T‖^2 / 2 +
    (l * (∑ j, (a j + b j)) + (l / 2) * ∑ j, ∑ k, |T j k|)
def hxMin (U : Fin p → F) (Z : Fin p → Fin p → F) (l : ℝ) (y : F)
    (a b : HxV p) (T : HxM p) : Prop :=
  hxFeas a b T ∧ ∀ a' b' T', hxFeas a' b' T' →
    hxCost U Z l y a b T ≤ hxCost U Z l y a' b' T'

-- L1714-1735. false = plus, true = minus. Keep both beta signs independent.
noncomputable def hxA (v : HxC p) : HxV p := fun j => v (false, Sum.inl j)
noncomputable def hxB (v : HxC p) : HxV p := fun j => v (true, Sum.inl j)
noncomputable def hxR (v : HxC p) (s : Bool) : HxM p := fun j k => v (s, Sum.inr (j,k))
noncomputable def hxT (v : HxC p) : HxM p := fun j k => hxR v false j k - hxR v true j k
noncomputable def hxLift (a b : HxV p) (T : HxM p) : HxC p :=
  WithLp.toLp 2 (fun i : HxI p => Sum.elim
    (fun j => if i.1 then b j else a j)
    (fun jk => if i.1 then max (-T jk.1 jk.2) 0 else max (T jk.1 jk.2) 0) i.2)
noncomputable def hxW (p : ℕ) (l : ℝ) : HxC p :=
  WithLp.toLp 2 (fun i : HxI p => Sum.elim (fun _ => l) (fun _ => l / 2) i.2)

noncomputable def hxX (U : Fin p → F) (Z : Fin p → Fin p → F) : HxC p →ₗ[ℝ] F where
  toFun v := hxFit U Z (hxA v) (hxB v) (hxT v)
  map_add' v w := by
    simp only [hxFit, hxA, hxB, hxT, hxR, PiLp.add_apply, add_sub_add_comm,
      add_div, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c v := by
    change hxFit U Z (hxA (c • v)) (hxB (c • v)) (hxT (c • v)) =
      c • hxFit U Z (hxA v) (hxB v) (hxT v)
    simp only [hxFit, hxA, hxB, hxT, hxR, PiLp.smul_apply, smul_eq_mul, ← mul_sub,
      mul_div_assoc, mul_smul, smul_add, Finset.smul_sum]

-- The first block enforces coordinatewise nonnegativity, the second the row budgets.
noncomputable def hxD (p : ℕ) : HxC p →ₗ[ℝ] (HxJ p → ℝ) where
  toFun v := Sum.elim (fun i => v i)
    (fun j => hxA v j + hxB v j - ∑ k, (hxR v false j k + hxR v true j k))
  map_add' v w := by
    funext i
    cases i with
    | inl i => rfl
    | inr j =>
      change hxA (v + w) j + hxB (v + w) j -
          (∑ k, (hxR (v + w) false j k + hxR (v + w) true j k)) =
        (hxA v j + hxB v j - ∑ k, (hxR v false j k + hxR v true j k)) +
        (hxA w j + hxB w j - ∑ k, (hxR w false j k + hxR w true j k))
      simp only [hxA, hxB, hxR, PiLp.add_apply, Finset.sum_add_distrib]
      abel
  map_smul' c v := by
    funext i
    cases i with
    | inl i => rfl
    | inr j =>
      change hxA (c • v) j + hxB (c • v) j -
          (∑ k, (hxR (c • v) false j k + hxR (c • v) true j k)) =
        c • (hxA v j + hxB v j - ∑ k, (hxR v false j k + hxR v true j k))
      simp only [hxA, hxB, hxR, PiLp.smul_apply, smul_sub, smul_add, Finset.smul_sum]

-- Symmetry concerns the signed interaction, while both split diagonals vanish.
noncomputable def hxL (p : ℕ) : HxC p →ₗ[ℝ] HxK p where
  toFun v := (fun jk => hxT v jk.1 jk.2 - hxT v jk.2 jk.1, fun sj => hxR v sj.1 sj.2 sj.2)
  map_add' v w := by
    refine Prod.ext ?_ rfl
    funext jk
    change hxT (v + w) jk.1 jk.2 - hxT (v + w) jk.2 jk.1 =
      (hxT v jk.1 jk.2 - hxT v jk.2 jk.1) + (hxT w jk.1 jk.2 - hxT w jk.2 jk.1)
    simp only [hxT, hxR, PiLp.add_apply]
    abel
  map_smul' c v := by
    refine Prod.ext ?_ rfl
    funext jk
    change hxT (c • v) jk.1 jk.2 - hxT (c • v) jk.2 jk.1 =
      c • (hxT v jk.1 jk.2 - hxT v jk.2 jk.1)
    simp only [hxT, hxR, PiLp.smul_apply, smul_sub]

lemma hxFeasIff (v : HxC p) : hqFeas (hxD p) (hxL p) v ↔
    (∀ i, 0 ≤ v i) ∧
    (∀ j, (∑ k, (hxR v false j k + hxR v true j k)) ≤ hxA v j + hxB v j) ∧
    (∀ j k, hxT v j k = hxT v k j) ∧ (∀ s j, hxR v s j j = 0) := by
  constructor
  · rintro ⟨hD, hL⟩
    refine ⟨fun i => hD (.inl i), fun j => ?_, fun j k => ?_, fun s j => ?_⟩
    · apply sub_nonneg.mp
      exact hD (.inr j)
    · apply sub_eq_zero.mp
      exact congrFun (congrArg Prod.fst hL) (j, k)
    · exact congrFun (congrArg Prod.snd hL) (s, j)
  · rintro ⟨hn, hb, hs, hd⟩
    constructor
    · rintro (i | j)
      · exact hn i
      · exact sub_nonneg.mpr (hb j)
    · refine Prod.ext ?_ ?_
      · funext jk
        exact sub_eq_zero.mpr (hs jk.1 jk.2)
      · funext sj
        exact hd sj.1 sj.2

lemma hxLiftA (a b : HxV p) (T : HxM p) : hxA (hxLift a b T) = a := by
  rfl

lemma hxLiftB (a b : HxV p) (T : HxM p) : hxB (hxLift a b T) = b := by
  rfl

lemma hxLiftT (a b : HxV p) (T : HxM p) : hxT (hxLift a b T) = T := by
  funext j k
  change max (T j k) 0 - max (-T j k) 0 = T j k
  rcases le_total 0 (T j k) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

lemma hxLiftAbs (a b : HxV p) (T : HxM p) (j k : Fin p) :
    hxR (hxLift a b T) false j k + hxR (hxLift a b T) true j k = |T j k| := by
  change max (T j k) 0 + max (-T j k) 0 = |T j k|
  rcases le_total 0 (T j k) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

lemma hxLiftFeas {a b : HxV p} {T : HxM p} (h : hxFeas a b T) :
    hqFeas (hxD p) (hxL p) (hxLift a b T) := by
  apply (hxFeasIff _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨s, j | ⟨j, k⟩⟩
    · cases s
      · exact (h.1 j).1
      · exact (h.1 j).2.1
    · cases s
      · exact le_max_right (T j k) 0
      · exact le_max_right (-T j k) 0
  · intro j
    simp only [hxLiftAbs, hxLiftA, hxLiftB]
    exact (h.1 j).2.2.2
  · rw [hxLiftT]
    exact h.2
  · intro s j
    cases s
    · change max (T j j) 0 = 0
      rw [(h.1 j).2.2.1, max_self]
    · change max (-T j j) 0 = 0
      rw [(h.1 j).2.2.1, neg_zero, max_self]

lemma hxDom {v : HxC p} (h : hqFeas (hxD p) (hxL p) v) (j k : Fin p) :
    |hxT v j k| ≤ hxR v false j k + hxR v true j k := by
  have hn := ((hxFeasIff v).mp h).1
  have hp : 0 ≤ hxR v false j k := hn (false, Sum.inr (j, k))
  have hm : 0 ≤ hxR v true j k := hn (true, Sum.inr (j, k))
  change |hxR v false j k - hxR v true j k| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [hp, hm]

lemma hxMerge {v : HxC p} (h : hqFeas (hxD p) (hxL p) v) :
    hxFeas (hxA v) (hxB v) (hxT v) := by
  obtain ⟨hn, hr, hs, hd⟩ := (hxFeasIff v).mp h
  refine ⟨?_, hs⟩
  intro j
  refine ⟨hn (false, Sum.inl j), hn (true, Sum.inl j), ?_, ?_⟩
  · change hxR v false j j - hxR v true j j = 0
    rw [hd false j, hd true j, sub_zero]
  · refine le_trans ?_ (hr j)
    exact Finset.sum_le_sum fun k _ => hxDom h j k

lemma hxPrice (l : ℝ) (v : HxC p) : ⟪hxW p l, v⟫ =
    l * (∑ j, (hxA v j + hxB v j)) +
      (l / 2) * ∑ j, ∑ k, (hxR v false j k + hxR v true j k) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Real.inner_apply]
  change ((∑ j, l * hxB v j) + ∑ j, ∑ k, (l / 2) * hxR v true j k) +
      ((∑ j, l * hxA v j) + ∑ j, ∑ k, (l / 2) * hxR v false j k) = _
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  abel

-- Any split feasible point collapses to a feasible unsplit point.
-- Its original objective cannot be larger, even for zero penalty.
omit [FiniteDimensional ℝ F] in
lemma hxMergeCost (U : Fin p → F) (Z : Fin p → Fin p → F) {l : ℝ} (y : F)
    (hl : 0 ≤ l) (v : HxC p) (hv : hqFeas (hxD p) (hxL p) v) :
    hxCost U Z l y (hxA v) (hxB v) (hxT v) ≤ hqCost (hxX U Z) (hxW p l) y v := by
  unfold hxCost hqCost
  rw [hxPrice]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hl (by norm_num : (0 : ℝ) ≤ 2))
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hxDom hv j k

omit [FiniteDimensional ℝ F] in
lemma hxLiftCost (U : Fin p → F) (Z : Fin p → Fin p → F) (l : ℝ) (y : F)
    (a b : HxV p) (T : HxM p) :
    hqCost (hxX U Z) (hxW p l) y (hxLift a b T) = hxCost U Z l y a b T := by
  unfold hqCost hxCost
  rw [hxPrice]
  change ‖y - hxFit U Z (hxA (hxLift a b T)) (hxB (hxLift a b T))
    (hxT (hxLift a b T))‖^2 / 2 + _ = _
  simp only [hxLiftA, hxLiftB, hxLiftT, hxLiftAbs]

omit [FiniteDimensional ℝ F] in
lemma hxMinimal {U : Fin p → F} {Z : Fin p → Fin p → F} {l : ℝ} {y : F}
    {a b : HxV p} {T : HxM p} (hl : 0 ≤ l) (hm : hxMin U Z l y a b T) :
    hqMin (hxX U Z) (hxD p) (hxL p) (hxW p l) y (hxLift a b T) := by
  refine ⟨hxLiftFeas hm.1, fun v hv => ?_⟩
  rw [hxLiftCost]
  exact (hm.2 _ _ _ (hxMerge hv)).trans (hxMergeCost U Z y hl v hv)

-- L1748-1751, L1774-1784. Work with the supplied split optimizer x
-- throughout. This step also works for independent penalty weights in w.
lemma hxSplitRepresentation (U : Fin p → F) (Z : Fin p → Fin p → F)
    (w : HxC p) (y : F) (x : HxC p)
    (hx : hqMin (hxX U Z) (hxD p) (hxL p) w y x) :
    let X := hxX U Z
    let D := hxD p
    let L := hxL p
    let S := hqFace D L x
    let c := hqPinv (X.comp (hqP S)) (y - hqPinv ((hqP S).comp X.adjoint) w)
    ∃ r : HxC p, r ∈ X.ker ⊓ S ∧ x = c + r ∧ ∀ i ∈ hqActive D x, 0 < D (c + r) i := by
  have hxS : x ∈ hqFace (hxD p) (hxL p) x := by
    refine ⟨hx.1.2, fun i hi => ?_⟩
    exact le_antisymm (le_of_not_gt hi) (hx.1.1 i)
  obtain ⟨r, hr, he⟩ := hqProjected (hxX U Z) _ x w y hxS (hqOptimal hx)
  refine ⟨r, hr, he, fun i hi => ?_⟩
  exact (congrArg (fun z => 0 < hxD p z i) he).mp hi

-- Lemma 1, L1800-1823. Centering profiles out the intercept (L366-370).
-- [REPAIR] SAFE_GENERALIZATION: U and Z are arbitrary fixed columns in
-- finite-dimensional real response space; centered predictors and their
-- centered pairwise products are included. No design-rank condition is used.
-- [REPAIR] IMPLICIT_GUARD: l is the nonnegative penalty weight of (5).
-- The first clause takes every split solution in L1714-1750 with the
-- weights of (5), including noncanonical splits at l=0 (L1735). Symmetry
-- is imposed on the signed difference (L1729). The second clause lifts
-- each original (5) solution, leaving both beta coordinates unchanged.
def claim_1 : Prop :=
  ∀ (p : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (U : Fin p → F) (Z : Fin p → Fin p → F)
    (l : ℝ) (y : F), 0 ≤ l →
    let X := hxX U Z
    let D := hxD p
    let L := hxL p
    let w := hxW p l
    let representation := fun x : HxC p =>
      let S := hqFace D L x
      let c := hqPinv (X.comp (hqP S)) (y - hqPinv ((hqP S).comp X.adjoint) w)
      ∃ r : HxC p, r ∈ X.ker ⊓ S ∧ x = c + r ∧ ∀ i ∈ hqActive D x, 0 < D (c + r) i
    (∀ x : HxC p, hqMin X D L w y x → representation x) ∧
    (∀ (a b : HxV p) (T : HxM p), hxMin U Z l y a b T → representation (hxLift a b T))

theorem prove_claim_1 : claim_1 := by
  intro p F _ _ _ U Z l y hl
  exact ⟨fun x hx => hxSplitRepresentation U Z (hxW p l) y x hx,
    fun a b T hm => hxSplitRepresentation U Z (hxW p l) y (hxLift a b T) (hxMinimal hl hm)⟩

end Audit.A11509
