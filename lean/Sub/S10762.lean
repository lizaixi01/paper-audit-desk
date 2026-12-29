import Audit.A10219
import Audit.A10219s4
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.MeasurableSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10762

open Matrix hiding mul_inv_rev zpow_neg
open MeasureTheory Audit.A10219 Audit.A10219s4
open scoped Matrix.Norms.L2Operator RealInnerProductSpace ENNReal
variable {n r : ℕ}
local instance orthMeasHere (a : ℕ) : MeasurableSpace (Orth a) := borel (Orth a)
local instance orthBorelHere (a : ℕ) : BorelSpace (Orth a) := ⟨rfl⟩
private def claim1_isFrame (X : RMat n r) := Xᵀ * X = 1
private def claim1_uniformFrameMeasure (μ : Measure (RMat n r)) : Prop :=
  IsProbabilityMeasure μ ∧ μ {X | claim1_isFrame X} = 1 ∧
    ∀ Q : RMat n n, Qᵀ * Q = 1 → μ.map (fun X : RMat n r => Q * X) = μ
private def claim1_randomOrthogonalModel (μ : Measure (RMat n r × RMat n r)) : Prop :=
  IsProbabilityMeasure μ ∧ claim1_uniformFrameMeasure (μ.map Prod.fst) ∧
    claim1_uniformFrameMeasure (μ.map Prod.snd)
private noncomputable abbrev claim1_rbar := barR
private def claim1_randomOrthogonalEvent (m k : ℕ) (C : ℝ) (Z : RMat m k × RMat m k) : Prop :=
  (∀ i, (∑ a, Z.1 i a ^ 2) ≤ C * barR m k / m) ∧
  ∀ i j, |∑ a, Z.1 i a * Z.2 j a| ≤ C * Real.log m * Real.sqrt (barR m k) / m
private theorem huProb (hn : 0 < n) : IsProbabilityMeasure (uniformOrth n hn) := by
  have := orthCompact hn
  exact ⟨Measure.haarMeasure_self (K₀ := (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ :
    TopologicalSpace.PositiveCompacts (Orth n)))⟩
private theorem huLeft (hn : 0 < n) : (uniformOrth n hn).IsMulLeftInvariant := by
  have := orthCompact hn
  unfold uniformOrth
  infer_instance
private theorem frame_first (h : r ≤ n) (U : Orth n) : claim1_isFrame (firstCols h U) := by
  unfold claim1_isFrame
  ext i j
  have hu : ((U : RMat n n)ᵀ * (U : RMat n n)) (Fin.castLE h i) (Fin.castLE h j) = (1 : RMat n n) (Fin.castLE h i) (Fin.castLE h j) := congrFun (congrFun (show (U : RMat n n)ᵀ * (U : RMat n n) = 1 from orthGram U) _) _
  rw [Matrix.one_apply] at hu ⊢
  simp only [Fin.castLE_inj] at hu
  exact hu
private theorem first_action (h : r ≤ n) (Q U : Orth n) :
    (Q : RMat n n) * firstCols h U = firstCols h (Q * U) := by
  ext i j
  rfl
private theorem firstMeas (h : r ≤ n) : Measurable (firstCols h) := by
  refine Continuous.measurable ?_
  unfold firstCols
  fun_prop
private theorem toOrth (Q : RMat n n) (h : Qᵀ * Q = 1) :
    ∃ U : Orth n, (U : RMat n n) = Q := by
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp h
  exact ⟨⟨Q, by
    change star Q * Q = 1 ∧ Q * star Q = 1
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using And.intro h hh⟩,rfl⟩
private theorem extend_orth (h : r ≤ n) {X : RMat n r} (hx : claim1_isFrame X) :
    ∃ U : Orth n, firstCols h U = X := by
  classical
  let s : Set (Fin n) := {i | i.val < r}
  let v := fun j : Fin n => (WithLp.toLp 2 (fun i : Fin n =>
    if e : j.val < r then X i ⟨j.val,e⟩ else 0) : EuclideanSpace ℝ (Fin n))
  have ho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    let a : Fin r := ⟨i.val.val, i.property⟩
    let b : Fin r := ⟨j.val.val, j.property⟩
    have he : a = b ↔ i = j :=
      ⟨fun u => Subtype.ext (Fin.ext (congrArg (fun k : Fin r => k.val) u)),fun u => by subst j; rfl⟩
    have hf : (Xᵀ * X) a b = (1 : RMat r r) a b :=
      congrFun (congrFun (show Xᵀ * X = 1 from hx) a) b
    rw [Matrix.one_apply] at hf
    simp only [he] at hf
    rw [← hf, Matrix.mul_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro k _
    have hi : i.val.val < r := i.property
    have hj : j.val.val < r := j.property
    simp [v,hi,hj,a,b,mul_comm]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) ho
  let Q : RMat n n := Matrix.of (fun i j => b j i)
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    have he := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [PiLp.inner_apply] at he
    simp only [Real.inner_apply] at he
    rw [Matrix.one_apply, ← he, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rfl
  obtain ⟨U,hu⟩ := toOrth Q hQ
  refine ⟨U,?_⟩
  ext i j
  change (U : RMat n n) i (Fin.castLE h j) = X i j
  rw [hu]
  change b (Fin.castLE h j) i = _
  rw [hb _ (show Fin.castLE h j ∈ s from j.isLt)]
  simp [v,j.isLt]
private theorem multMeas (Q : RMat n n) :
    Measurable (fun X : RMat n r => Q * X) := by
  refine Continuous.measurable ?_
  fun_prop
private theorem frameSide (h : r ≤ n) (hn : 0 < n) :
    claim1_uniformFrameMeasure ((uniformOrth n hn).map (firstCols h)) := by
  have q := huProb hn
  have q' := huLeft hn
  have hm := firstMeas h
  refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_,?_⟩
  · have hh : MeasurableSet {X : RMat n r | claim1_isFrame X} :=
      (isClosed_eq (show Continuous (fun X : RMat n r => Xᵀ * X) by fun_prop)
        continuous_const).measurableSet
    rw [Measure.map_apply hm hh]
    have he : firstCols h ⁻¹' {X : RMat n r | claim1_isFrame X} = Set.univ :=
      Set.eq_univ_of_forall (frame_first h)
    rw [he,measure_univ]
  · intro Q hQ
    obtain ⟨V,rfl⟩ := toOrth Q hQ
    rw [Measure.map_map (multMeas _) hm]
    have e : (fun X : RMat n r => (V : RMat n n) * X) ∘ firstCols h =
        firstCols h ∘ (fun U : Orth n => V * U) := funext (first_action h V)
    rw [e, ← Measure.map_map hm (measurable_const_mul V), map_mul_left_eq_self]
private theorem average (h : r ≤ n) (hn : 0 < n) (μ : Measure (RMat n r))
    (hu : claim1_uniformFrameMeasure μ) (s : Set (RMat n r)) (hs : MeasurableSet s) :
    μ s = uniformOrth n hn ((fun U : Orth n => firstCols h U⁻¹) ⁻¹' s) := by
  let m := uniformOrth n hn
  have hm : IsProbabilityMeasure m := huProb hn
  have hl : m.IsMulLeftInvariant := huLeft hn
  have hp := hu.1
  let A := fun (z : Orth n × RMat n r) => (z.1⁻¹ : Orth n).val * z.2
  have ha : Measurable A := by
    refine Continuous.measurable ?_
    unfold A
    fun_prop
  have hat := ha hs
  have left (U : Orth n) : μ (Prod.mk U ⁻¹' (A ⁻¹' s)) = μ s := by
    have q := hu.2.2 (U⁻¹ : Orth n).val (orthGram _)
    have he := congrArg (fun ν : Measure (RMat n r) => ν s) q
    simp only [Measure.map_apply (multMeas _) hs] at he
    exact he
  have right (X : RMat n r) (hx : claim1_isFrame X) :
      m ((fun U => (U,X)) ⁻¹' (A ⁻¹' s)) =
        m ((fun U : Orth n => firstCols h U⁻¹) ⁻¹' s) := by
    obtain ⟨V,rfl⟩ := extend_orth h hx
    have he : (fun U => (U,firstCols h V)) ⁻¹' (A ⁻¹' s) =
        (fun U : Orth n => V⁻¹ * U) ⁻¹' ((fun U : Orth n => firstCols h U⁻¹) ⁻¹' s) := by
      ext U
      simp only [Set.mem_preimage,A,first_action,mul_inv_rev,inv_inv]
    rw [he, measure_preimage_mul]
  have hb : MeasurableSet {X : RMat n r | claim1_isFrame X} :=
      (isClosed_eq (show Continuous (fun X : RMat n r => Xᵀ * X) by fun_prop)
        continuous_const).measurableSet
  have haef : ∀ᵐ X ∂μ, claim1_isFrame X := by
    apply (ae_iff_prob_eq_one ?_).mpr hu.2.1
    exact measurableSet_setOfPred.mp hb
  have hleft : (m.prod μ) (A ⁻¹' s) = μ s := by
    rw [Measure.prod_apply hat]
    simp_rw [left]
    simp
  rw [← hleft,Measure.prod_apply_symm hat]
  calc
    _ = ∫⁻ _ : RMat n r, m ((fun U : Orth n => firstCols h U⁻¹) ⁻¹' s) ∂μ :=
      lintegral_congr_ae (haef.mono right)
    _ = _ := by simp [m]
private theorem frameLaw (h : r ≤ n) (hn : 0 < n) (μ : Measure (RMat n r))
    (hu : claim1_uniformFrameMeasure μ) :
    μ = (uniformOrth n hn).map (firstCols h) := by
  ext s hs
  exact (average h hn μ hu s hs).trans
    (average h hn _ (frameSide h hn) s hs).symm
private abbrev PairMat (n r : ℕ) := RMat n r × RMat n r
private def projPair (h : r ≤ n) (Z : OP n n) : PairMat n r :=
  (firstCols h Z.1,firstCols h Z.2)
private theorem eventMeas (C : ℝ) :
    MeasurableSet {Z : PairMat n r | claim1_randomOrthogonalEvent n r C Z} := by
  simp only [claim1_randomOrthogonalEvent,Set.ofPred_and,Set.ofPred_forall]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    apply measurableSet_le _ measurable_const
    fun_prop
  · apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply measurableSet_le _ measurable_const
    fun_prop
private theorem pairPush (hn : 0 < n) (h : r ≤ n) (μ : Measure (OP n n))
    (hu : coupled hn hn μ) : claim1_randomOrthogonalModel (μ.map (projPair h)) := by
  have hp := hu.1
  have hm := firstMeas h
  have hm2 : Measurable (projPair h) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  refine ⟨⟨by rw [Measure.map_apply hm2 MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_,?_⟩
  · rw [Measure.map_map measurable_fst hm2]
    change claim1_uniformFrameMeasure (μ.map (firstCols h ∘ Prod.fst))
    rw [← Measure.map_map hm measurable_fst,hu.2.1]
    exact frameSide h hn
  · rw [Measure.map_map measurable_snd hm2]
    change claim1_uniformFrameMeasure (μ.map (firstCols h ∘ Prod.snd))
    rw [← Measure.map_map hm measurable_snd,hu.2.2]
    exact frameSide h hn
private theorem agree (h : r ≤ n) (C : ℝ) (μ : Measure (OP n n)) :
    (μ.map (projPair h)) {Z | claim1_randomOrthogonalEvent n r C Z} =
      μ {Z | orthBounds h C Z} := by
  have hm := firstMeas h
  have hm2 : Measurable (projPair h) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  rw [Measure.map_apply hm2 (eventMeas C)]
  rfl
private theorem diagonal_pair {C : ℝ} {A B : RMat n r}
    (ha : claim1_randomOrthogonalEvent n r C (A,A))
    (hb : claim1_randomOrthogonalEvent n r C (B,B)) :
    claim1_randomOrthogonalEvent n r C (A,B) := by
  refine ⟨ha.1,?_⟩
  intro i j
  let T := C * Real.log n * Real.sqrt (claim1_rbar n r) / n
  have xa : (∑ k, A i k ^ 2) ≤ T := by
    have t := (le_abs_self _).trans (ha.2 i i)
    simpa only [sq] using t
  have xb : (∑ k, B j k ^ 2) ≤ T := by
    have t := (le_abs_self _).trans (hb.2 j j)
    simpa only [sq] using t
  have t0 : 0 ≤ T := (Finset.sum_nonneg (fun k _ => sq_nonneg _)).trans xa
  apply abs_le_of_sq_le_sq _ t0
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ (A i) (B j)).trans
  rw [sq T]
  exact mul_le_mul xa xb (Finset.sum_nonneg (fun k _ => sq_nonneg _)) t0

private theorem use_diag (h : r ≤ n) (hn : 0 < n) (C a : ℝ)
    (bound : ∀ μ : Measure (OP n n), coupled hn hn μ →
      1 - a ≤ μ.real {Z | orthBounds h C Z})
    (ν : Measure (PairMat n r)) (hu : claim1_randomOrthogonalModel ν) :
    1 - 2 * a ≤ ν.real {Z | claim1_randomOrthogonalEvent n r C Z} := by
  have hp := hu.1
  let E : Set (PairMat n r) := {Z | claim1_randomOrthogonalEvent n r C Z}
  let D : Set (RMat n r) := {A | (A,A) ∈ E}
  let S : Set (PairMat n r) := Prod.fst ⁻¹' D
  let T : Set (PairMat n r) := Prod.snd ⁻¹' D
  have hd : MeasurableSet D :=
    (show Measurable (fun A : RMat n r => (A,A)) from measurable_id.prodMk measurable_id) (eventMeas C)
  have hs : MeasurableSet S := measurable_fst hd
  have ht : MeasurableSet T := measurable_snd hd
  let m := uniformOrth n hn
  have hm : IsProbabilityMeasure m := huProb hn
  let dup : Orth n → OP n n := fun U => (U,U)
  have du : Measurable dup := measurable_id.prodMk measurable_id
  have hh : coupled hn hn (m.map dup) := by
    refine ⟨⟨by rw [Measure.map_apply du MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_,?_⟩
    · rw [Measure.map_map measurable_fst du]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd du]; exact Measure.map_id
  have hb : 1 - a ≤ (m.map (firstCols h)).real D := by
    have k := bound _ hh
    rw [Measure.real,← agree h,Measure.map_map
      (show Measurable (projPair h) from
        ((firstMeas h).comp measurable_fst).prodMk ((firstMeas h).comp measurable_snd)) du,
      Measure.map_apply _ (eventMeas C)] at k
    · rw [Measure.real, Measure.map_apply (firstMeas h) hd]
      exact k
    · exact (firstMeas h).prodMk (firstMeas h)
  have hS : 1 - a ≤ ν.real S := by
    unfold S
    rw [Measure.real, ← Measure.map_apply measurable_fst hd,frameLaw h hn _ hu.2.1]
    exact hb
  have hT : 1 - a ≤ ν.real T := by
    unfold T
    rw [Measure.real, ← Measure.map_apply measurable_snd hd,frameLaw h hn _ hu.2.2]
    exact hb
  have hu' := measureReal_union_le (μ:=ν) Sᶜ Tᶜ
  rw [← Set.compl_inter,probReal_compl_eq_one_sub (hs.inter ht),
      probReal_compl_eq_one_sub hs,probReal_compl_eq_one_sub ht] at hu'
  have hn' : S ∩ T ⊆ E := fun Z hz => diagonal_pair (A:=Z.1) (B:=Z.2) hz.1 hz.2
  exact le_trans (by linarith) (measureReal_mono (μ:=ν) hn')
private theorem stiefel (h : r ≤ n) (hn : 0 < n) (μ : Measure (RMat n r))
    (hu : claim1_uniformFrameMeasure μ) : IsUniformStiefelMeasure μ := by
  have hp := hu.1
  refine ⟨measure_univ,hu.2.1,hu.2.2,?_⟩
  intro Q hQ
  have hm : Measurable (fun X : RMat n r => X * Q) := by
    refine Continuous.measurable ?_
    fun_prop
  have hs : MeasurableSet {X : RMat n r | claim1_isFrame X} :=
    (isClosed_eq (show Continuous (fun X : RMat n r => Xᵀ * X) by fun_prop)
      continuous_const).measurableSet
  have h' : claim1_uniformFrameMeasure (μ.map (fun X : RMat n r => X * Q)) := by
    refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_,?_⟩
    · rw [Measure.map_apply hm hs]
      have hsub : {X : RMat n r | claim1_isFrame X} ⊆
          (fun X : RMat n r => X * Q) ⁻¹' {X | claim1_isFrame X} := by
        intro X hX
        change Xᵀ * X = 1 at hX
        change (X * Q)ᵀ * (X * Q) = 1
        rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ X Q,hX,Matrix.one_mul,hQ]
      exact le_antisymm prob_le_one (hu.2.1 ▸ measure_mono hsub)
    · intro V hV
      rw [Measure.map_map (multMeas _) hm]
      have he : (fun X : RMat n r => V * X) ∘ (fun X : RMat n r => X * Q) =
          (fun X : RMat n r => X * Q) ∘ (fun X : RMat n r => V * X) := funext (fun X => (Matrix.mul_assoc V X Q).symm)
      rw [he,← Measure.map_map hm (multMeas _),hu.2.2 V hV]
  exact (frameLaw h hn _ h').trans (frameLaw h hn _ hu).symm
private theorem toLeft (μ : Measure (RMat n r)) (h : IsUniformStiefelMeasure μ) :
    claim1_uniformFrameMeasure μ := ⟨⟨h.1⟩,h.2.1,h.2.2.1⟩
private theorem fromStiefel (μ : Measure (PairMat n r)) (h : IsRandomOrthogonalPair μ) :
    claim1_randomOrthogonalModel μ := ⟨⟨h.1⟩,toLeft _ h.2.1,toLeft _ h.2.2⟩
private theorem toStiefel (h : r ≤ n) (hn : 0 < n)
    (μ : Measure (PairMat n r)) (hu : claim1_randomOrthogonalModel μ) :
    IsRandomOrthogonalPair μ :=
  ⟨hu.1.measure_univ,stiefel h hn _ hu.2.1,stiefel h hn _ hu.2.2⟩
private theorem tail_scale (C t s : ℝ) (hc : 0 < C) (ht : 0 ≤ t) (hs : 0 < s)
    (h : t^3 ≤ s) (hb : s ≤ C*t*Real.sqrt s) :
    C*t*Real.sqrt s ≤ C^2 * Real.sqrt (s*t) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    simp
  have hroot : Real.sqrt s ≤ C*t := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hs)
    rwa [Real.mul_self_sqrt hs.le]
  have hh : t ≤ C^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    calc
      t*t^2 = t^3 := by ring
      _ ≤ s := h
      _ = Real.sqrt s ^ 2 := (Real.sq_sqrt hs.le).symm
      _ ≤ (C*t)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
      _ = C^2*t^2 := mul_pow _ _ _
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt hs.le,Real.sq_sqrt (by positivity)]
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ C^2*t*s by positivity) using 1 <;> ring
private theorem trace_rows (h : r ≤ n) (U : Orth n) :
    (∑ i, rowE (firstCols h U) i) = (r:ℝ) := by
  let X := firstCols h U
  have hx : Xᵀ * X = 1 := frame_first h U
  have ee (j : Fin r) : (∑ i, (firstCols h U i j)^2) = 1 := by
    have he : (Xᵀ * X) j j = (1 : RMat r r) j j := by rw [hx]
    rw [Matrix.mul_apply,Matrix.one_apply_eq] at he
    simp only [sq]
    exact he
  unfold rowE
  rw [Finset.sum_comm]
  simp [ee]
private theorem foot_bound (h : r ≤ n) (hr : 0 < r) (hn : 0 < n) (C : ℝ)
    (hc : 0 < C) (H : Real.log n ^ 3 ≤ r)
    (U : Orth n) (hu : orthBounds h C (U,U)) :
    C * Real.log n * Real.sqrt (barRank n r) / n ≤
      C^2 * Real.sqrt (r*Real.log n) / n := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have hbar : barRank n r = (r:ℝ) := by
    apply max_eq_left
    rcases le_total (Real.log (n:ℝ)) 1 with u|u
    · exact u.trans (by exact_mod_cast hr)
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ u (n:=2)) hlog]) H
  let T := C * Real.log n * Real.sqrt (barRank n r) / n
  have he : (r:ℝ) ≤ C*Real.log n*Real.sqrt (barRank n r) := by
    have hrow (i : Fin n) : rowE (firstCols h U) i ≤ T := by
      have hf : |((firstCols h U) * (firstCols h U)ᵀ) i i| ≤ T := hu.2 i i
      apply le_trans _ ((le_abs_self _).trans hf)
      simp only [rowE,Matrix.mul_apply,Matrix.transpose_apply,sq]
      exact le_rfl
    have hm := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow i)
    rw [trace_rows,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
    apply hm.trans_eq
    unfold T
    field_simp
  rw [hbar] at he ⊢
  exact div_le_div_of_nonneg_right (tail_scale _ _ _ hc hlog hr' H he) hn'.le
private theorem diag_exists (h : r ≤ n) (hn : 0 < n) (C : ℝ)
    (hu : ∀ μ : Measure (OP n n), coupled hn hn μ →
      0 < μ.real {Z | orthBounds h C Z}) :
    ∃ U : Orth n, orthBounds h C (U,U) := by
  let m := uniformOrth n hn
  have hm : IsProbabilityMeasure m := huProb hn
  let dup : Orth n → OP n n := fun U => (U,U)
  have du : Measurable dup := measurable_id.prodMk measurable_id
  have hh : coupled hn hn (m.map dup) := by
    refine ⟨⟨by rw [Measure.map_apply du MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_,?_⟩
    · rw [Measure.map_map measurable_fst du]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd du]; exact Measure.map_id
  have hp := hu _ hh
  have ht : MeasurableSet {Z | orthBounds h C Z} :=
    (show Measurable (projPair h) from ((firstMeas h).comp measurable_fst).prodMk
      ((firstMeas h).comp measurable_snd)) (eventMeas C)
  rw [Measure.real, Measure.map_apply du ht] at hp
  have hs : (dup ⁻¹' {Z | orthBounds h C Z}).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun he => (ne_of_gt hp) (by rw [he, measure_empty,ENNReal.toReal_zero]))
  exact hs
private theorem p_scale (n : ℕ) (c : ℝ) :
    c * (n:ℝ)^(-3:ℤ) * Real.log n = c * Real.log n / (n:ℝ)^3 := by
  rw [zpow_neg,show (3:ℤ) = ((3:ℕ):ℤ) by rfl,zpow_natCast]
  ring
theorem solution : Audit.A10219.claim_4 ↔ Audit.A10219s4.claim_1 := by
  constructor
  · rintro ⟨C,c,A,B,hC,hc,_,_,H⟩
    refine ⟨C,2*c,hC,by positivity,?_⟩
    intro n r hn h μ hu
    have hm := fromStiefel μ hu
    have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    have hp := hm.1
    change 1 - 2*c*Real.log n/(n:ℝ)^3 ≤
      μ.real {Z | claim1_randomOrthogonalEvent n r C Z}
    by_cases hr : 0 < r
    · have t := use_diag h hn C (c*Real.log n/(n:ℝ)^3) (by
        intro ν hv
        rw [← p_scale]
        exact (H n r hr h ν hv).1) μ hm
      rwa [show 2*c*Real.log n/(n:ℝ)^3 = 2*(c*Real.log n/(n:ℝ)^3) by ring]
    have hz : r = 0 := by omega
    subst r
    have ha : {Z | claim1_randomOrthogonalEvent n 0 C Z} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro Z
      have hrb : 0 ≤ barR n 0 := le_max_of_le_left (by simp)
      simp only [Set.mem_ofPred_eq,claim1_randomOrthogonalEvent, Finset.univ_eq_empty,
        Finset.sum_empty,abs_zero]
      exact ⟨fun _ => by positivity, fun _ _ => by positivity⟩
    rw [ha,Measure.real,measure_univ,ENNReal.toReal_one]
    exact sub_le_self _ (by positivity)
  · rintro ⟨C,c,hC,hc,H⟩
    refine ⟨C,c,1,C^2,hC,hc,by norm_num,by positivity,?_⟩
    intro n r hr h μ hu
    have hn := hr.trans_le h
    have hmain (ν : Measure (OP n n)) (hv : coupled hn hn ν) :
        1 - c * (n:ℝ)^(-3:ℤ) * Real.log n ≤ ν.real {Z | orthBounds h C Z} := by
      have hi := H n r hn h _ (toStiefel h hn _ (pairPush hn h ν hv))
      change _ ≤ ((ν.map (projPair h)) {Z | claim1_randomOrthogonalEvent n r C Z}).toReal at hi
      rw [agree] at hi
      rw [p_scale]
      exact hi
    refine ⟨hmain μ hu,?_⟩
    intro Hrank
    rw [one_mul] at Hrank
    by_cases ht : 0 < 1 - c * (n:ℝ)^(-3:ℤ) * Real.log n
    · obtain ⟨U,hU⟩ := diag_exists h hn C (fun ν hv => ht.trans_le (hmain ν hv))
      have hs := foot_bound h hr hn C hC Hrank U hU
      have hp := hu.1
      refine (hmain μ hu).trans (measureReal_mono ?_)
      exact fun Z hz i j => (hz.2 i j).trans hs
    exact le_trans (not_lt.mp ht) ENNReal.toReal_nonneg

end Sub.S10762
