import Mathlib
import Audit.A3546
import Audit.A3546s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3546s5

open MeasureTheory ProbabilityTheory Audit.A3546
open Audit.A3546s5 (IndepFamily origFamily origMeasure transFamily transMeasure zetaRec etaPrime bPrime)

private theorem gammaLaw (x : ℝ) :
    Audit.A3546s5.invGammaMeasure x = Audit.A3546.invGammaMeasure x := by
  simp only [Audit.A3546s5.invGammaMeasure,Audit.A3546s5.invGammaDensity,
    Audit.A3546.invGammaMeasure,invGammaPDFReal,one_div]

variable {Ω : Type} [MeasurableSpace Ω]
private theorem familyLaw {I : Type} (F : I → Ω → ℝ) (μ : Measure Ω)
    (ν : I → Measure ℝ) (mf : ∀ i, Measurable (F i)) :
    IndepFamily F μ ν ↔ iIndepFun F μ ∧ ∀ i, μ.map (F i) = ν i := by
  classical
  have ev (s : Finset I) (t : I → Set ℝ) :
      {ω | ∀ i ∈ s, F i ω ∈ t i} = ⋂ i ∈ s, F i ⁻¹' t i := by
    ext ω
    simp
  constructor
  · intro h
    have law (i : I) : μ.map (F i) = ν i := by
      ext u hu
      rw [Measure.map_apply (mf i) hu]
      specialize h {i} (fun _ => u) (fun _ => hu)
      rw [ev] at h
      simpa using h
    refine ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_,law⟩
    intro s t ht
    let u : I → Set ℝ := fun i => if i ∈ s then t i else Set.univ
    have mu (i : I) : MeasurableSet (u i) := by
      by_cases hi : i ∈ s
      · simpa [u,hi] using ht i hi
      · simp [u,hi]
    have events : {ω | ∀ i ∈ s, F i ω ∈ u i} = {ω | ∀ i ∈ s, F i ω ∈ t i} := by
      ext ω
      exact ⟨fun hw i hi => by simpa [u,hi] using hw i hi,fun hw i hi => by simpa [u,hi] using hw i hi⟩
    rw [← ev,← events,h s u mu]
    exact Finset.prod_congr rfl (fun i hi => by rw [← law i,Measure.map_apply (mf i) (mu i)]; simp [u,hi])
  · rintro ⟨ind,law⟩ s t ht
    rw [ev,iIndepFun_iff_measure_inter_preimage_eq_mul.mp ind s (fun i _ => ht i)]
    exact Finset.prod_congr rfl (fun i _ => by rw [← law i,Measure.map_apply (mf i) (ht i)])

private theorem fromIndex {I J : Type} (e : J ≃ I) (F : I → Ω → ℝ) (G : J → Ω → ℝ)
    (μ : Measure Ω) (ν : I → Measure ℝ) (same : ∀ j, F (e j) = G j)
    (mg : ∀ j, Measurable (G j)) :
    IndepFamily F μ ν ↔ iIndepFun G μ ∧ ∀ j, μ.map (G j) = ν (e j) := by
  have mf (i : I) : Measurable (F i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [same]
    exact mg j
  have ie : iIndepFun G μ ↔ iIndepFun F μ := by
    rw [← show (fun j => F (e j)) = G from funext same]
    exact iIndepFun_precomp_of_bijective (β := fun _ => ℝ) (μ := μ) (f := F) e.bijective
  rw [familyLaw F μ ν mf,ie]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h j
    rw [← same]
    exact h _
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [same]
    exact h j

private abbrev Low (l N : ℕ) := {k : ℕ // l < k ∧ k ≤ N}
private abbrev Base (l N : ℕ) := {k : ℕ // l ≤ k ∧ k ≤ N}
private def lowE (l N : ℕ) : {k : ℕ // k ∈ Finset.Ioc l N} ≃ Low l N :=
  Equiv.subtypeEquivRight (fun _ => Finset.mem_Ioc)
private def baseE (l N : ℕ) : {k : ℕ // k ∈ Finset.Icc l N} ≃ Base l N :=
  Equiv.subtypeEquivRight (fun _ => Finset.mem_Icc)

private def inputs (l N : ℕ) (η b : ℕ → Ω → ℝ) (i : BurkeInIdx l N) (ω : Ω) : ℝ :=
  match i with
  | Sum.inl k => η k.1 ω
  | Sum.inr k => b k.1 ω

private theorem beforeStep {l N : ℕ} (P : Measure Ω) (α β : ℕ → ℝ)
    (η b : ℕ → Ω → ℝ)
    (me : ∀ k, l < k → k ≤ N → Measurable (η k))
    (mb : ∀ k, l ≤ k → k ≤ N → Measurable (b k)) :
    IndepFamily (origFamily l N η b) P (origMeasure l N α β) ↔
    iIndepFun (inputs l N η b) P ∧
    (∀ k, l < k → k ≤ N → P.map (η k) = invGammaMeasure (α k)) ∧
    (∀ k, l ≤ k → k ≤ N → P.map (b k) = invGammaMeasure (β k)) := by
  let e : BurkeInIdx l N ≃ Low l N ⊕ Base l N := Equiv.sumCongr (lowE l N) (baseE l N)
  have mg (i : BurkeInIdx l N) : Measurable (inputs l N η b i) := by
    rcases i with ⟨k,hk⟩|⟨k,hk⟩
    · exact me k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2
    · exact mb k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rw [fromIndex e _ (inputs l N η b) P _ (by intro j; cases j <;> rfl) mg]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h
    exact ⟨fun k u v => (h (.inl ⟨k,Finset.mem_Ioc.mpr ⟨u,v⟩⟩)).trans (gammaLaw (α k)),
      fun k u v => (h (.inr ⟨k,Finset.mem_Icc.mpr ⟨u,v⟩⟩)).trans (gammaLaw (β k))⟩
  · rintro ⟨a,c⟩ (⟨k,hk⟩|⟨k,hk⟩)
    · exact (a k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2).trans (gammaLaw _).symm
    · exact (c k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).trans (gammaLaw _).symm

private noncomputable def stateAt (l : ℕ) (η b : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  rowInsertZeta l (fun j => η j ω) (fun j => b j ω) k

private noncomputable def firstOut (l : ℕ) (η b : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  rowInsertEtaOut l (fun j => η j ω) (fun j => b j ω) k

private noncomputable def secondOut (l : ℕ) (η b : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  rowInsertBOut l (fun j => η j ω) (fun j => b j ω) k

private noncomputable def outputs (l N : ℕ) (η b : ℕ → Ω → ℝ) (i : BurkeOutIdx l N) (ω : Ω) : ℝ :=
  match i with
  | Sum.inl k => firstOut l η b k.1 ω
  | Sum.inr (Sum.inl k) => secondOut l η b k.1 ω
  | Sum.inr (Sum.inr ()) => stateAt l η b N ω

private theorem agreeState {l N : ℕ} (hl : 1 ≤ l) (η b x y : ℕ → Ω → ℝ)
    (ex : ∀ k, l < k → k ≤ N → x k = η k)
    (ey : ∀ k, l ≤ k → k ≤ N → y k = b k)
    (k : ℕ) (lo : l ≤ k) (hi : k ≤ N) :
    zetaRec l x y k = stateAt l η b k := by
  induction k with
  | zero => omega
  | succ j ih =>
    funext ω
    by_cases e : j+1 = l
    · subst l
      simp [stateAt,zetaRec,rowInsertZeta,ey (j+1) le_rfl hi]
    · have lt : l < j+1 := by omega
      have er := congrFun (ih (by omega) (by omega)) ω
      unfold stateAt at er ⊢
      simp only [zetaRec,rowInsertZeta,ite_eq_right (not_le.mpr lt),
          ite_eq_right (not_lt.mpr lo),ite_eq_right e,ey _ lo hi,ex _ lt hi,er]

private theorem outMeas {l N : ℕ} (x y : ℕ → Ω → ℝ)
    (mx : ∀ k, Measurable (x k)) (my : ∀ k, Measurable (y k))
    (i : Low l N ⊕ Low l N ⊕ Unit) : Measurable (transFamily l N x y i) := by
  have mz (j : ℕ) : Measurable (zetaRec l x y j) := by
    induction j with
    | zero => exact my 0
    | succ k ih =>
      by_cases h : k+1 ≤ l
      · simpa [zetaRec,h] using my (k+1)
      · simp only [zetaRec,ite_eq_right h]
        exact (my _).mul (measurable_const.add (ih.div (mx _)))
  rcases i with k | (k | u)
  · exact (my _).mul (measurable_const.add ((mx _).div (mz _)))
  · exact ((mz _).inv.add (mx _).inv).inv
  · exact mz N

private theorem afterStep {l N : ℕ} (hl : 1 ≤ l) (hlt : l < N)
    (P : Measure Ω) (α β : ℕ → ℝ) (η b x y : ℕ → Ω → ℝ)
    (ex : ∀ k, l < k → k ≤ N → x k = η k)
    (ey : ∀ k, l ≤ k → k ≤ N → y k = b k)
    (mx : ∀ k, Measurable (x k)) (my : ∀ k, Measurable (y k)) :
    IndepFamily (transFamily l N x y) P (transMeasure l N α β) ↔
    iIndepFun (outputs l N η b) P ∧
    (∀ k, l < k → k ≤ N → P.map (firstOut l η b k) = invGammaMeasure (α k)) ∧
    (∀ k, l < k → k ≤ N → P.map (secondOut l η b k) = invGammaMeasure (β k)) ∧
    P.map (stateAt l η b N) = invGammaMeasure (β l) := by
  let e : BurkeOutIdx l N ≃ Low l N ⊕ Low l N ⊕ Unit :=
    Equiv.sumCongr (lowE l N) (Equiv.sumCongr (lowE l N) (Equiv.refl Unit))
  have same (i : BurkeOutIdx l N) : transFamily l N x y (e i) = outputs l N η b i := by
    rcases i with ⟨k,hk⟩ | (⟨k,hk⟩|⟨⟩)
    · obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hk
      change etaPrime l x y k = firstOut l η b k
      funext ω
      rw [etaPrime,firstOut,rowInsertEtaOut,ite_eq_right (not_le.mpr lo),
        ey k lo.le hi,ex k lo hi,agreeState hl η b x y ex ey (k-1) (by omega) (by omega)]
      rfl
    · obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hk
      change bPrime l x y k = secondOut l η b k
      funext ω
      rw [bPrime,secondOut,rowInsertBOut,ite_eq_right (not_le.mpr lo),
        ex k lo hi,agreeState hl η b x y ex ey (k-1) (by omega) (by omega)]
      rfl
    · exact agreeState hl η b x y ex ey N hlt.le le_rfl
  rw [fromIndex e _ (outputs l N η b) P _ same (fun j => by rw [← same];exact outMeas x y mx my _)]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h
    exact ⟨fun k u v => (h (.inl ⟨k,Finset.mem_Ioc.mpr ⟨u,v⟩⟩)).trans (gammaLaw (α k)),
      fun k u v => (h (.inr (.inl ⟨k,Finset.mem_Ioc.mpr ⟨u,v⟩⟩))).trans (gammaLaw (β k)),
      (h (.inr (.inr ()))).trans (gammaLaw (β l))⟩
  · rintro ⟨a,c,d⟩ (⟨k,hk⟩ | (⟨k,hk⟩|⟨⟩))
    · exact (a k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2).trans (gammaLaw _).symm
    · exact (c k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2).trans (gammaLaw _).symm
    · exact d.trans (gammaLaw _).symm

theorem solution : Audit.A3546.claim_5 ↔ Audit.A3546s5.claim_1 := by
  constructor
  · intro h N l hl hlt α β ha hb he W mw P pr η b me mb ind
    obtain ⟨hi,ey,bylaw⟩ := (beforeStep P α β η b (l := l) (N := N)
      (fun i _ _ => me i) (fun i _ _ => mb i)).mp ind
    apply (afterStep hl hlt P α β η b η b (fun _ _ _ => rfl) (fun _ _ _ => rfl) me mb).mpr
    exact h l N hl hlt α β ha hb he W P η b (fun i _ _ => me i) (fun i _ _ => mb i) hi ey bylaw
  · intro h l N hl hlt α β ha hb he W mw P pr η b me mb ind lawη lawb
    let x : ℕ → W → ℝ := fun i => if l < i ∧ i ≤ N then η i else fun _ => 0
    let y : ℕ → W → ℝ := fun i => if l ≤ i ∧ i ≤ N then b i else fun _ => 0
    have ex (i : ℕ) (u : l < i) (v : i ≤ N) : x i = η i := ite_eq_left ⟨u,v⟩
    have ey (i : ℕ) (u : l ≤ i) (v : i ≤ N) : y i = b i := ite_eq_left ⟨u,v⟩
    have mx (i : ℕ) : Measurable (x i) := by
      dsimp [x]
      split
      · rename_i a; exact me i a.1 a.2
      · exact measurable_const
    have my (i : ℕ) : Measurable (y i) := by
      dsimp [y]
      split
      · rename_i a; exact mb i a.1 a.2
      · exact measurable_const
    have eq : origFamily l N x y = origFamily l N η b := by
      funext s
      rcases s with ⟨i,hi⟩|⟨i,hi⟩
      · exact ex _ hi.1 hi.2
      · exact ey _ hi.1 hi.2
    apply (afterStep hl hlt P α β η b x y ex ey mx my).mp
    apply h N l hl hlt α β ha hb he W P x y mx my
    rw [eq]
    exact (beforeStep P α β η b me mb).mpr ⟨ind,lawη,lawb⟩

end Sub.S3546s5
