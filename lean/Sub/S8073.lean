import Mathlib
import Audit.A4038

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8073

open Audit.A4038 Finset Filter
open scoped Classical Topology
variable {n m : ℕ} {X : lsrX n m} {A B : lsrA m} {r u : lsrV n}
  {C s : ℝ} {p g q : lsrV m} {f : ℝ → ℝ}

-- The right derivative is governed by signed slopes, without any
-- restriction on the proposed direction. Absolute values in (6.21)
-- agree with them on the forward directions of the frozen statement.
def minSlope (X : lsrX n m) (A : lsrA m) (u : lsrV n) (s : ℝ) :=
  (∀ j∈A, s ≤ lsrDot (X j) u) ∧ ∃ j∈A, s=lsrDot (X j) u

theorem signedRay (hr : lsrResidue X r A C) (h : minSlope X A u s)
    (ray : lsrMaxRay X r u f) : -lsrForward f=s := by
  obtain ⟨lower,j,hj,eq⟩ := h
  let d := fun i => lsrDot (X i) u
  let c := fun i => lsrDot (X i) r
  have corr (t : ℝ) (i) : lsrCorr X (r-lsrScale t u) i=c i-t*d i := by
    rw [lsrCorr,lsrDotSub,lsrDotScaleR]
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin m, -(C-t*s) ≤ c i-t*d i ∧
      (i∉A → c i-t*d i ≤ C-t*s) := by
    apply Filter.eventually_all.mpr
    intro i
    have cont : ContinuousAt (fun t => c i-t*d i) 0 := by fun_prop
    have best : ContinuousAt (fun t => C-t*s) 0 := by fun_prop
    by_cases a : i∈A
    · have hit : c i=C := hr.2.1 i a
      have lt : -(C-0*s)<c i-0*d i := by linarith [hr.1]
      exact (best.neg.eventually_lt cont lt).mono fun _ v =>
        ⟨v.le,fun b => (b a).elim⟩
    · have both : -C < c i ∧ c i < C := abs_lt.mp (hr.2.2 i a)
      have lt : -(C-0*s)<c i-0*d i := by linarith
      have gt : c i-0*d i < C-0*s := by linarith
      exact ((best.neg.eventually_lt cont lt).and (cont.eventually_lt best gt)).mono
        fun _ v => ⟨v.1.le,fun _ => v.2.le⟩
  have localEq : f =ᶠ[𝓝[Set.Ici (0:ℝ)] 0] (fun t => C-t*s) := by
    filter_upwards [nhdsWithin_le_nhds small,self_mem_nhdsWithin] with t ht pt
    have sup := ray t pt
    apply le_antisymm
    · obtain ⟨i,hi⟩ := sup.2
      rw [←hi,corr]
      refine abs_le.mpr ⟨(ht i).1,?_⟩
      by_cases a : i∈A
      · have hit : c i=C := hr.2.1 i a
        have le : s ≤ d i := lower i a
        linarith [mul_le_mul_of_nonneg_left le (show 0 ≤ t from pt)]
      · exact (ht i).2 a
    · have e : d j=s := eq.symm
      have v := (le_abs_self _).trans (sup.1 j)
      rwa [corr,e,show c j=C from hr.2.1 j hj] at v
  have hd : HasDerivAt (fun t : ℝ => C-t*s) (-s) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const s).const_sub C
  have slope := hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem localEq Set.self_mem_Ici
  rw [lsrForward,slope.derivWithin (uniqueDiffOn_Ici 0 _ Set.self_mem_Ici),neg_neg]

theorem activeSlope (ha : lsrFace X A g) :
    minSlope X A (lsrDir X A g) (lsrGauge A g) := by
  obtain ⟨j,hj⟩ := ha.ne
  exact ⟨fun _ h => (lsrEqual ha h).ge,j,hj,(lsrEqual ha hj).symm⟩

theorem stageSlope (hx : lsrDesign X) (ha : lsrFace X A g) (hb : lsrFace X B q)
    (hh : lsrHat X A B g p) : minSlope X A (lsrDir X B q) (lsrGauge B q) := by
  obtain ⟨sub,_,proj⟩ := lsrHatProj hx ha hb hh
  obtain ⟨j,hj⟩ := hb.ne
  refine ⟨?_,j,sub hj,(lsrEqual hb hj).symm⟩
  intro i hi
  have positive := lsrGaugePos ha
  have positive' := lsrGaugePos hb
  have valid := (lsrConeTangent hx hh.1 hh.2.2 hi).1
  rw [lsrDotSub,proj,lsrDotScaleR,lsrEqual ha hi] at valid
  have le := sub_nonpos.mp valid
  field_simp at le
  exact le

-- Averaging the active slopes against the simplex representation
-- bounds their minimum by a single inner product with the nearest point.
theorem upper (hx : lsrDesign X) (ha : lsrFace X A g) (hb : lsrFace X B q)
    (hh : lsrHat X A B g p) (unit : lsrLoss u = 1)
    (low : ∀ j∈A, s ≤ lsrDot (X j) u) : s ≤ lsrGauge B q := by
  obtain ⟨w,nonneg,total,eq⟩ := (lsrHatConstr hx ha hb hh).1
  have bound : s ≤ lsrDot (lsrNear X B q) u := by
    rw [eq,lsrDotMix]
    have sum := sum_le_sum (s:=A) fun j hj =>
      mul_le_mul_of_nonneg_left (low j hj) (nonneg j hj)
    rwa [←sum_mul,total,one_mul] at sum
  have cauchy := lsrZero (lsrDir X B q-u)
  rw [lsrLossEq,lsrUnit hb,unit] at cauchy
  rw [lsrNear,lsrDotScale] at bound
  exact bound.trans (mul_le_of_le_one_right (lsrGaugePos hb).le (by linarith))

theorem bestDecrease (hx : lsrDesign X) (hr : lsrResidue X r A C)
    (ha : lsrFace X A g) (hb : lsrFace X B q) (hh : lsrHat X A B g p)
    (unit : lsrLoss u = 1) (ray : lsrMaxRay X r u f) :
    -lsrForward f ≤ lsrGauge B q := by
  obtain ⟨i,hi,least⟩ := A.exists_min_image (fun j => lsrDot (X j) u) ha.ne
  have slope : minSlope X A u (lsrDot (X i) u) := ⟨least,i,hi,rfl⟩
  rw [signedRay hr slope ray]
  exact upper hx ha hb hh unit least

theorem prove_claim_91 : Audit.A4038.claim_91 := by
  intro n m X r A B C g q p hx hr ha hb hh
  have stage := stageSlope hx ha hb hh
  refine ⟨?_,?_,?_⟩
  · obtain ⟨j,hj,eq⟩ := stage.2
    exact ⟨fun i hi => (stage.1 i hi).trans (le_abs_self _),j,hj,
      eq.trans (abs_of_nonneg ((lsrGaugePos hb).le.trans (stage.1 j hj))).symm⟩
  · intro u s _ unit pos low
    apply upper hx ha hb hh unit
    intro i hi
    simpa only [abs_of_nonneg (pos i hi)] using low.1 i hi
  · intro a b rayA rayB
    have e := signedRay hr stage rayB
    refine ⟨e,?_,?_⟩
    · intro u f _ unit _ ray
      rw [e]
      exact bestDecrease hx hr ha hb hh unit ray
    · rw [←signedRay hr (activeSlope ha) rayA,←e,neg_div_neg_eq]

end Sub.S8073
