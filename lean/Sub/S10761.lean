import Audit.A10219
import Audit.A10219s54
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
namespace Sub.S10761

open Matrix hiding mul_inv_rev
open MeasureTheory Audit.A10219 Audit.A10219s54
open scoped Matrix.Norms.L2Operator RealInnerProductSpace ENNReal
variable {n r : ℕ}
local instance orthMeasHere (a : ℕ) : MeasurableSpace (Orth a) := borel (Orth a)
local instance orthBorelHere (a : ℕ) : BorelSpace (Orth a) := ⟨rfl⟩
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
theorem solution : Audit.A10219.claim_54 ↔ Audit.A10219s54.claim_1 := by
  constructor
  · rintro ⟨K,c,hK,hc,h⟩
    refine ⟨K,2*c+1,hK,by positivity,?_⟩
    intro β
    by_cases bh : 0 < β
    · obtain ⟨N,hN⟩ := h β bh
      refine ⟨N+1, by omega, ?_⟩
      intro n r hn hr μ hu
      have hn' : 0 < n := by omega
      have hp := hu.1
      have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn')
      have he : 0 ≤ (n:ℝ)^(-β) := by positivity
      by_cases hr' : 0 < r
      · have hi := use_diag hr hn' (K*β) (c*(n:ℝ)^(-β))
          (fun ν hf => hN n r hr' hr ν (by omega) hf) μ hu
        exact le_trans (by linarith) hi
      · have hz : r = 0 := by omega
        subst r
        have ha : {Z | claim1_randomOrthogonalEvent n 0 (K*β) Z} = Set.univ := by
          apply Set.eq_univ_of_forall
          intro Z
          have hrb : 0 ≤ claim1_rbar n 0 := le_max_of_le_left (by simp)
          simp only [Set.mem_ofPred_eq,claim1_randomOrthogonalEvent, Finset.univ_eq_empty,
            Finset.sum_empty,abs_zero]
          exact ⟨fun _ => by positivity, fun _ _ => by positivity⟩
        rw [ha,measure_univ,ENNReal.toReal_one]
        exact sub_le_self _ (by positivity)
    · refine ⟨1,by decide,?_⟩
      intro n r hn hr μ hu
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      have hbound := Real.one_le_rpow hn' (neg_nonneg.mpr (not_lt.mp bh))
      exact le_trans (sub_nonpos.mpr (one_le_mul_of_one_le_of_one_le (by linarith) hbound))
        ENNReal.toReal_nonneg
  · rintro ⟨K,c,hK,hc,h⟩
    refine ⟨K,c,hK,hc,?_⟩
    intro β hb
    obtain ⟨N,hN,t⟩ := h β
    refine ⟨N,?_⟩
    intro n r hr hnr μ hn hu
    have hi := t n r hn hnr _ (pairPush (hr.trans_le hnr) hnr μ hu)
    rw [agree hnr] at hi
    exact hi

end Sub.S10761
