import Mathlib
import Audit.A3528
import Audit.A3528s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s2

open Audit.A3528 SimpleGraph Matrix
open Audit.A3528s2 (adjMat onesMat quantumWalk ebasis permMat distMat IsAssocScheme
  AdmitsPSTAt IsDiameter IsAntipodalFibresSizeTwo)
open Classical
variable {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
  {d n : ℕ}

private abbrev reMat (f : V ≃ W) := Matrix.reindexAlgEquiv ℂ ℂ f

private theorem reApply (e : G ≃g H) (A : Matrix V V ℂ) (i j : V) :
    reMat e.toEquiv A (e i) (e j) = A i j := by
  change A (e.toEquiv.symm (e.toEquiv i)) (e.toEquiv.symm (e.toEquiv j)) = A i j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

private theorem mapAdj (e : G ≃g H) :
    reMat e.toEquiv (adjMat G) = adjMat H := by
  ext i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  rw [reApply e]
  simp [adjMat,e.map_adj_iff]

private theorem walkRe (e : G ≃g H) (t : ℝ) :
    reMat e.toEquiv (quantumWalk (adjMat G) t) = quantumWalk (adjMat H) t := by
  unfold quantumWalk
  let r := reMat e.toEquiv
  let f := r.toLinearEquiv.toContinuousLinearEquiv
  refine (f.map_tsum (f := fun k : ℕ =>
    ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (adjMat G) ^ k)).trans ?_
  refine tsum_congr fun k => ?_
  change reMat e.toEquiv (((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (adjMat G) ^ k) = _
  rw [map_smul,map_pow,mapAdj e]

private theorem basisEq (u : V) : ebasis u = Pi.single u (1 : ℂ) := by
  funext x
  simp [ebasis,Pi.single_apply]

private theorem movePST (e : G ≃g H) (t : ℝ) :
    AdmitsPSTAt G t → AdmitsPSTAt H t := by
  simp only [AdmitsPSTAt, basisEq, Matrix.mulVec_single_one,funext_iff, Matrix.col_apply,
    Pi.smul_apply,Pi.single_apply]
  rintro ⟨a,b,hne,z,he⟩
  refine ⟨e a,e b,e.injective.ne hne,z,?_⟩
  intro w
  obtain ⟨u,rfl⟩ := e.surjective w
  rw [← walkRe e,reApply e,he]
  simp only [e.injective.eq_iff]

private theorem walkFin (X : SimpleGraph (Fin n)) (t : ℝ) :
    quantumWalk (adjMat X) t = transitionMatrix X t := by
  unfold quantumWalk transitionMatrix
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_congr fun k => ?_
  rw [smul_pow, smul_smul, div_eq_mul_inv, mul_comm]
  rfl

private theorem finPST (X : SimpleGraph (Fin n)) (t : ℝ) :
    AdmitsPSTAt X t ↔ HasPSTAt X t := by
  simp only [AdmitsPSTAt,HasPSTAt,walkFin,basisEq]

private theorem moveScheme (e : G ≃g H) (S : Fin (d+1) → Matrix V V ℂ)
    (hs : IsAssocScheme S) (hb : Audit.A3528s2.BelongsToScheme G S) :
    IsAssocScheme (fun i => reMat e.toEquiv (S i)) ∧
      Audit.A3528s2.BelongsToScheme H (fun i => reMat e.toEquiv (S i)) := by
  obtain ⟨ho,hz,ht,ha,p,hp⟩ := hs
  obtain ⟨c,hc⟩ := hb
  refine ⟨⟨?_,?_,?_,?_,p,?_⟩,c,?_⟩
  · simp only [ho,map_one]
  · intro i x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    simp only [reApply e]
    exact hz i u v
  · intro i
    ext x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    simp only [Matrix.transpose_apply,reApply e]
    exact congrArg (fun M : Matrix V V ℂ => M u v) (ht i)
  · rw [← map_sum,ha]
    rfl
  · intro i j
    rw [← map_mul,hp,map_sum]
    simp only [map_smul]
  · rw [← mapAdj e,hc,map_sum]
    simp only [map_smul]

private theorem finScheme (X : SimpleGraph (Fin n)) (S : Fin (d+1) → Matrix (Fin n) (Fin n) ℂ) :
    (IsAssocScheme S ∧ Audit.A3528s2.BelongsToScheme X S) ↔ BelongsToScheme X S := by
  constructor
  · rintro ⟨⟨ho,hz,ht,ha,p,hp⟩,hb⟩
    exact ⟨⟨hz,ho,ht,ha,fun i j => ⟨p i j,hp i j⟩⟩,hb⟩
  · rintro ⟨⟨hz,ho,ht,ha,hp⟩,hb⟩
    choose p h using hp
    exact ⟨⟨ho,hz,ht,ha,p,h⟩,hb⟩

private theorem relabelCount (e : G ≃g H) {p : V → Prop} {q : W → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x ↔ q (e x)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ (fun x _ y _ he => e.injective he) ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).mp (Finset.mem_filter.mp hx).2⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).mpr (Finset.mem_filter.mp hy).2⟩,rfl⟩

omit [DecidableRel H.Adj] in
private theorem moveRegular (e : G ≃g H)
    (hr : Audit.A3528s2.IsDistanceRegular G) (hd : IsDiameter G d) :
    ∃ b c, IsDistanceRegular H d b c := by
  obtain ⟨hc,b,c,hb⟩ := hr
  obtain ⟨hd,x,y,hxy⟩ := hd
  have upper : ∀ a b : W, H.dist a b ≤ d := by
    intro a b
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    rw [e.dist_eq]
    exact hd u v
  refine ⟨b,c,e.connected_iff.mp hc,⟨upper,e x,e y,(e.dist_eq x y).trans hxy⟩,?_,?_⟩
  · intro i _ a b hi
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    rw [e.dist_eq] at hi
    refine Eq.trans ?_ (hb u v i hi).2
    symm
    apply relabelCount e
    intro z
    rw [e.map_adj_iff,e.dist_eq]
  · intro i _ _ a b hi
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    rw [e.dist_eq] at hi
    refine Eq.trans ?_ (hb u v i hi).1
    symm
    apply relabelCount e
    intro z
    rw [e.map_adj_iff,e.dist_eq]

private theorem reverseRegular {X : SimpleGraph (Fin n)} {b c : ℕ → ℕ} (hr : IsDistanceRegular X d b c) :
    Audit.A3528s2.IsDistanceRegular X ∧ IsDiameter X d := by
  obtain ⟨hc,hd,hb,ha⟩ := hr
  refine ⟨⟨hc,b,fun k => if k = 0 then 0 else c k,?_⟩,hd⟩
  intro u v i hi
  have hle : i ≤ d := hi ▸ hd.1 u v
  refine ⟨?_,hb i hle u v hi⟩
  by_cases hz : i = 0
  · rw [hz] at hi ⊢
    simp only [if_true, Nat.zero_sub]
    have hv : u = v := hc.dist_eq_zero_iff.mp hi
    subst v
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro w _ hw
    exact hw.1.ne (hc.dist_eq_zero_iff.mp hw.2)
  · simp only [if_neg hz]
    exact ha i (by omega) hle u v hi

private theorem reversePair (σ : Equiv.Perm V) (h : ∀ i, σ (σ i) = i) (x y : V) :
    σ y = x ↔ σ x = y := by
  constructor <;> intro he <;> rw [← he,h]

private theorem distOfPerm (σ : Equiv.Perm V)
    (hs : ∀ x, σ (σ x) = x) (ht : permMat σ = distMat G d) (i j : V) :
    G.dist i j = d ↔ j = σ i := by
  have q := congrArg (fun T : Matrix V V ℂ => T i j) ht
  simp only [permMat,distMat,Matrix.of_apply,reversePair σ hs i j] at q
  by_cases he : σ i = j <;> by_cases hd : G.dist i j = d <;>
    simp [he,hd,eq_comm (a := j)] at q ⊢

private theorem antipodes (σ : Equiv.Perm V) (hf : ∀ x, σ x ≠ x)
    (hs : ∀ x, σ (σ x) = x) (ht : permMat σ = distMat G d) :
    IsAntipodalFibresSizeTwo G d := by
  have r := distOfPerm σ hs ht
  constructor
  · intro u
    have se : (Finset.univ.filter (fun v => v = u ∨ G.dist u v = d)) = {u,σ u} := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,r,
        Finset.mem_insert,Finset.mem_singleton]
    rw [se]
    simp [(hf u).symm]
  · intro u v w h k
    rw [r] at h k ⊢
    rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [hs]

private theorem backPerm {X : SimpleGraph (Fin n)} (e : G ≃g X)
    (A : Matrix V V ℂ) (ht : IsFixedPointFreeInvolutionMatrix (reMat e.toEquiv A)) :
    ∃ σ : Equiv.Perm V, A = permMat σ ∧ (∀ i, σ i ≠ i) ∧ (∀ i, σ (σ i) = i) := by
  obtain ⟨p,hf,hs,hp⟩ := ht
  let σ : Equiv.Perm V := (e.toEquiv.trans p).trans e.toEquiv.symm
  have he : ∀ x, e (σ x) = p (e x) := fun x => e.toEquiv.apply_symm_apply _
  have hσ : ∀ x, σ (σ x) = x := by
    intro x
    apply e.injective
    rw [he,he,hs]
  refine ⟨σ,?_,?_,hσ⟩
  · ext i j
    have h := hp (e i) (e j)
    rw [reApply e,← he] at h
    simp only [permMat,of_apply,reversePair σ hσ i j,h,e.injective.eq_iff]
  · intro x hx
    exact hf (e x) ((he x).symm.trans (congrArg e hx))

private theorem backDist {X : SimpleGraph (Fin n)} (e : G ≃g X)
    (A : Matrix V V ℂ) (ht : reMat e.toEquiv A = distMatrix X d) :
    A = distMat G d := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M (e i) (e j)) ht
  simpa only [distMatrix, distMat,Matrix.of_apply,reApply e,e.dist_eq] using h

private theorem backWalk {X : SimpleGraph (Fin n)} (e : G ≃g X)
    (A : Matrix V V ℂ) (t : ℝ) (z : ℂ) (h : transitionMatrix X t = z • reMat e.toEquiv A) :
    quantumWalk (adjMat G) t = z • A := by
  apply (reMat e.toEquiv).injective
  rw [walkRe e,walkFin,h,map_smul]

theorem solution : Audit.A3528.claim_2 ↔ Audit.A3528s2.claim_1 := by
  constructor
  · intro h T dt ft X dx d S hs hb t hp
    let m := Fintype.card T
    let Y := X.map (Fintype.equivFin T)
    let e : X ≃g Y := SimpleGraph.Iso.map (Fintype.equivFin T) X
    letI : DecidableRel Y.Adj := fun i j => Classical.propDecidable _
    let A := fun i => reMat e.toEquiv (S i)
    have hy := (finScheme Y A).mp (moveScheme e S hs hb)
    have pt := (finPST Y t).mp (movePST e t hp)
    obtain ⟨M,z,hm,hz,⟨i,hi⟩,hd⟩ := h m d Y A t hy pt
    subst M
    obtain ⟨σ,he,hf,hi⟩ := backPerm e (S i) hm
    refine ⟨S i,σ,z,he,hf,hi,backWalk e (S i) t z hz,⟨i,rfl⟩,?_⟩
    rintro ⟨r,g⟩
    obtain ⟨b,c,hc⟩ := moveRegular e r g
    have ht := backDist e (S i) (hd b c hc).2
    exact ⟨antipodes σ hf hi (he.symm.trans ht),ht⟩
  · intro h n d X S t hs hp
    obtain ⟨ha,hb⟩ := (finScheme X S).mpr hs
    obtain ⟨M,σ,z,he,hf,hi,hp,hk,hd⟩ := h X d S ha hb t ((finPST X t).mpr hp)
    refine ⟨M,z,⟨σ,hf,hi,?_⟩,?_,hk,?_⟩
    · intro i j
      simp only [he,permMat,Matrix.of_apply,reversePair σ hi i j]
    · rw [← walkFin]
      exact hp
    · intro b c r
      have ht := (hd (reverseRegular r)).2
      refine ⟨?_,ht⟩
      intro u
      have q := distOfPerm σ hi (he.symm.trans ht) u
      exact ⟨σ u,(q _).mpr rfl,fun v h => (q v).mp h⟩

end Sub.S3528s2
