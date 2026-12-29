import Mathlib
import Audit.A10219
import Audit.A10219s73

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s73

open Audit.A10219 Audit.A10219s73 MeasureTheory Filter
open scoped Classical
universe v
variable {n r : ℕ}

private theorem coins73 (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (μ : Measure (Fin n × Fin n → ULift.{v} Bool)) (δ : Fin n → Fin n → (Fin n × Fin n → ULift.{v} Bool) → ℝ),
      μ Set.univ = 1 ∧ IsIidBernoulli μ δ p := by
  let val : (ULift.{v} Bool) → ℝ := fun b => if b.down then 1 else 0
  let q : Measure (ULift.{v} Bool) := ENNReal.ofReal p • Measure.dirac (ULift.up true) +
    ENNReal.ofReal (1-p) • Measure.dirac (ULift.up false)
  haveI qi : IsProbabilityMeasure q := by
    constructor
    simp [q,Measure.smul_apply,← ENNReal.ofReal_add hp (sub_nonneg.mpr hp1)]
  let μ : Measure (Fin n × Fin n → (ULift.{v} Bool)) := Measure.pi (fun _ => q)
  let δ (i j : Fin n) (x : Fin n × Fin n → (ULift.{v} Bool)) : ℝ := val (x (i,j))
  have w (b : Bool) :
      q {a | if b then val a = 1 else val a = 0} =
      if b then ENNReal.ofReal p else ENNReal.ofReal (1-p) := by
    simp only [q,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,Set.indicator, Set.mem_setOf_eq,val]
    cases b <;> simp
  have c (S : Finset (Fin n × Fin n)) (b : Fin n × Fin n → Bool) :
      μ {x | ∀ e ∈ S, if b e then δ e.1 e.2 x = 1 else δ e.1 e.2 x = 0} =
      ∏ e ∈ S, if b e then ENNReal.ofReal p else ENNReal.ofReal (1-p) := by
    let f (e : Fin n × Fin n) := {a | if b e then val a = 1 else val a = 0}
    exact (Measure.pi_pi_finset (fun _ => q) f S).trans (Finset.prod_congr rfl fun e _ => w (b e))
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  refine ⟨μ,δ,measure_univ,?_,?_,?_,c⟩
  · intro i j
    exact (measurable_of_countable val).comp (measurable_pi_apply (i,j))
  · intro i j
    convert measure_empty (μ:=μ) using 2
    ext a
    simp only [Set.mem_setOf_eq,Set.notMem_empty,iff_false,δ,val]
    split <;> simp
  · intro i j
    simpa using c {(i,j)} (fun _ => true)

private def bits18 (n : ℕ) : Rows n n ≃ (Fin n × Fin n → Bool) where
  toFun S ij := decide (ij.2 ∈ S ij.1)
  invFun s i := Finset.univ.filter fun j => s (i,j) = true
  left_inv S := by ext;simp
  right_inv s := by funext v;simp

private theorem mass27 (p : ℝ) (S : Rows n n) :
    gridMass p S = ∏ e : Fin n × Fin n, if bits18 n S e then p else 1-p := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [bits18,Equiv.coe_fn_mk,decide_eq_true_eq]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  have a : (Finset.univ.filter fun j => j ∈ S i) = S i := by ext;simp
  have c := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun j => j ∈ S i)
  rw [a,Finset.card_univ,Fintype.card_fin] at c
  rw [a,show (Finset.univ.filter fun j => j ∉ S i).card = n-(S i).card by omega]
  rfl


private noncomputable def sample73 (S : Rows n n) (i j : Fin n) : ℝ :=
  if j ∈ S i then 1 else 0

private theorem sample73_inj : Function.Injective (sample73 (n:=n)) := by
  intro S T h
  ext i j
  have hh := congrFun (congrFun h i) j
  by_cases hs : j ∈ S i <;> by_cases ht : j ∈ T i <;> simp_all [sample73]

private theorem law73 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (δ : Fin n → Fin n → Ω → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hμ : μ Set.univ = 1)
    (h : IsIidBernoulli μ δ p) (event : (Fin n → Fin n → ℝ) → Prop) :
    μ.real {ω | event (fun i j => δ i j ω)} = gridPr p (fun S => event (sample73 S)) := by
  haveI : IsProbabilityMeasure μ := ⟨hμ⟩
  let f (ω : Ω) := fun i j => δ i j ω
  let t (S : Rows n n) := {ω | f ω = sample73 S}
  have meas (S : Rows n n) : MeasurableSet (t S) := by
    have mf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => h.1 i j
    exact measurableSet_eq_fun mf measurable_const
  have mass (S : Rows n n) : μ.real (t S) = gridMass p S := by
    have e : t S = {ω | ∀ e ∈ (Finset.univ : Finset (Fin n × Fin n)),
        if bits18 n S e then δ e.1 e.2 ω = 1 else δ e.1 e.2 ω = 0} := by
      ext ω
      simp only [t,f,Set.mem_setOf_eq,funext_iff,Finset.mem_univ,forall_const,Prod.forall,
        bits18,Equiv.coe_fn_mk,decide_eq_true_eq,sample73]
      exact forall_congr' fun i => forall_congr' fun j => by by_cases hj : j ∈ S i <;> simp [hj]
    rw [measureReal_def,e,h.2.2.2,ENNReal.toReal_prod,mass27]
    refine Finset.prod_congr rfl ?_
    intro ij _
    split <;> simp [ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  have aeV : ∀ᵐ ω ∂μ, ∀ i j, δ i j ω = 0 ∨ δ i j ω = 1 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_iff.mpr ?_
    simpa only [not_or] using h.2.1 i j
  let F := Finset.univ.filter (fun S : Rows n n => event (sample73 S))
  have disj : (↑F : Set (Rows n n)).PairwiseDisjoint t := by
    rw [Set.pairwiseDisjoint_iff]
    rintro a _ b _ ⟨ω,ha,hb⟩
    exact sample73_inj (Eq.trans (Eq.symm ha) hb)
  have un : {ω | event (fun i j => δ i j ω)} =ᵐ[μ] ⋃ S ∈ F, t S := by
    filter_upwards [aeV] with ω ho
    let S : Rows n n := fun i => Finset.univ.filter fun j => δ i j ω = 1
    have e : f ω = sample73 S := by
      ext i j
      rcases ho i j with ej|ej <;> simp [S,f,sample73,ej]
    change event (f ω) ↔ ω ∈ ⋃ S ∈ F, t S
    simp only [Set.mem_iUnion,F,Finset.mem_filter,Finset.mem_univ,true_and,exists_prop,t,Set.mem_setOf_eq]
    constructor
    · intro ev
      exact ⟨S,e ▸ ev,e⟩
    · rintro ⟨T,ev,ee⟩
      exact ee.symm ▸ ev
  rw [measureReal_congr un,measureReal_biUnion_finset disj (fun S _ => meas S)]
  simp only [F,mass,Finset.sum_filter,gridPr,gridMean,mul_ite,mul_one,mul_zero]

private theorem frame27 (V : RMat n r) :
    frame V ↔ ∀ j k, (∑ i, V i j * V i k) = if j=k then 1 else 0 := by
  constructor
  · intro h j k
    have e := congrArg (fun M : RMat r r => M j k) h
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using e
  · intro h
    unfold frame
    ext j k
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h j k


private abbrev cols (U : RMat n r) := fun (j : Fin r) (i : Fin n) => U i j

private theorem rows73 (hn : 0 < n) (V : RMat n r) : rowNormSq (cols V) = ⨆ i, rowE V i := by
  have e (l : List (Fin n)) (t : ℝ) :
      l.foldr (fun i w => max (rowE V i) w) 0 ≤ t ↔ (∀ i ∈ l, rowE V i ≤ t) ∧ 0 ≤ t := by
    induction l with
    | nil => simp
    | cons i l ih => simp [max_le_iff,ih,and_assoc]
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := (Set.finite_range (rowE V)).bddAbove
  change (List.finRange n).foldr (fun i w => max (rowE V i) w) 0 = _
  refine le_antisymm ((e _ _).mpr ⟨fun i _ => le_ciSup h i,?_⟩) ?_
  · exact (show 0 ≤ rowE V ⟨0,hn⟩ by unfold rowE; positivity).trans (le_ciSup h _)
  · exact ciSup_le fun i => ((e (List.finRange n) _).mp le_rfl).1 i (List.mem_finRange i)

private theorem coh73 (hn : 0 < n) (hr : 0 < r) (u : ℝ) (V : RMat n r) :
    (∀ i, rowE V i ≤ u * r / n) ↔ Audit.A10219s73.coherence (cols V) ≤ u := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [Audit.A10219s73.coherence,rows73 hn,div_mul_eq_mul_div,div_le_iff₀ pr,mul_comm (n:ℝ),← le_div_iff₀ pn]
  exact (ciSup_le_iff (Set.finite_range (rowE V)).bddAbove).symm

private theorem proj73 (W : RMat n r) : projFamily (cols W) = proj W := by
  ext i j
  simp [projFamily,proj,vecOuter,Matrix.sum_apply,cols,Matrix.mul_apply]

private theorem mat73 (U V : RMat n r) (p : ℝ) (S : Rows n n) :
    sMatrix (cols U) (cols V) p (sample73 S) = hPower U V p S 3 := by
  have E : rankOneSum (cols U) (cols V) = U * Matrix.transpose V := by
    ext i j
    simp [rankOneSum,vecOuter,Matrix.sum_apply,cols,Matrix.mul_apply]
  have m (X : RMat n n) : sampleMatrix (sample73 S) X = sampled S X := by
    ext i j
    simp [sampleMatrix,sample73,sampled]
  have op (X : RMat n n) :
      hOp (proj U) (proj V) p (sample73 S) X = hOperator U V p S X := by
    rw [hOp,m]
    rfl
  simp only [sMatrix,proj73,E,op]
  rfl

private def event73 (U V : RMat n r) (p t : ℝ) (D : Fin n → Fin n → ℝ) : Prop :=
  rowNorm (fun j => betaVec (cols U) (cols V) p D j) ≤ t ∧
    rowNorm (fun j => compProjVec (cols U) (alphaVec (cols U) (cols V) p D j)) ≤ t

private theorem grid73 (hn : 0 < n) (U V : RMat n r) (p t : ℝ) :
    gridPr p (fun S => event73 U V p t (sample73 S)) =
      gridPr p (fun S => let X := hPower U V p S 3
        rowSize (Matrix.transpose X * U) ≤ t ∧ rowSize ((1 - proj U) * (X * V)) ≤ t) := by
  apply congrArg (gridPr p (m:=n) (n:=n))
  funext S
  let X := hPower U V p S 3
  have e : betaVec (cols U) (cols V) p (sample73 S) = cols (Matrix.transpose X * U) := by
    ext j i
    simp only [betaVec,mat73,cols,X,Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _
  have f : (fun j => compProjVec (cols U) (alphaVec (cols U) (cols V) p (sample73 S) j)) =
        cols ((1 - proj U) * (X * V)) := by
    ext j i
    simp only [compProjVec,proj73,alphaVec,mat73]
    simp only [cols,matVec,X,Matrix.mul_apply]
  dsimp only [event73]
  rw [e,f,rowNorm,rowNorm,rows73 hn,rows73 hn]
  rfl

private theorem sampleBound73 (hn : 0 < n) (m : ℕ) (hmn : m ≤ n*n) :
    0 ≤ gridRate n n m ∧ gridRate n n m ≤ 1 := by
  unfold gridRate
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hmn

theorem solution : Audit.A10219.claim_73 ↔ Audit.A10219s73.claim_1 := by
  have rate (n m : ℕ) : (m:ℝ)/(n:ℝ)^2 = gridRate n n m := by rw [sq,gridRate]
  constructor
  · rintro ⟨C,c,hC,hc,h⟩
    refine ⟨C,c,hC,hc,?_⟩
    intro β hβ
    obtain ⟨A,hA,k⟩ := h β hβ
    refine ⟨A,hA,?_⟩
    intro a ha n r m hn hr hrn hm hmn u v hu hv cu cv
    dsimp only
    rw [rate]
    intro bud Ω _ μ δ hμ hd
    let U := Matrix.of fun i j => u j i
    let V := Matrix.of fun i j => v j i
    have ok : sampleOK U V m a :=
      ⟨hr,hrn,hrn,(frame27 U).mpr hu,(frame27 V).mpr hv,ha,
        ⟨(coh73 hn hr a U).mpr cu,(coh73 hn hr a V).mpr cv⟩,hm,hmn⟩
    obtain ⟨hp,hp1⟩ := sampleBound73 hn m hmn
    have e := law73 μ δ _ hp hp1 hμ hd (event73 U V (gridRate n n m) (C*Real.sqrt (a*r/n)))
    rw [grid73 hn] at e
    exact (k n r m U V a ok bud).trans_eq e.symm
  · rintro ⟨C,c,hC,hc,h⟩
    refine ⟨C,c,hC,hc,?_⟩
    intro β hβ
    obtain ⟨A,hA,k⟩ := h β hβ
    refine ⟨A,hA,?_⟩
    intro n r m U V a ok bud
    rcases ok with ⟨hr,hrn,_,hu,hv,ha,⟨cu,cv⟩,hm,hmn⟩
    have hn := hr.trans_le hrn
    obtain ⟨hp,hp1⟩ := sampleBound73 hn m hmn
    obtain ⟨μ,δ,hμ,hd⟩ := coins73 n _ hp hp1
    have g := k a ha n r m hn hr hrn hm hmn (cols U) (cols V)
      ((frame27 U).mp hu) ((frame27 V).mp hv) ((coh73 hn hr a U).mp cu) ((coh73 hn hr a V).mp cv) bud μ δ hμ
    rw [rate] at g
    have e := law73 μ δ _ hp hp1 hμ hd (event73 U V (gridRate n n m) (C*Real.sqrt (a*r/n)))
    rw [grid73 hn] at e
    exact (g hd).trans_eq e

end Sub.S10219s73
