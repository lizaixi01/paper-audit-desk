import Mathlib
import Audit.A3528
import Audit.A3528s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s10

open Audit.A3528 Audit.A3528s10 SimpleGraph Matrix
open Classical
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

private theorem seriesEq (G : SimpleGraph V) (t : ℝ) :
    Umat V G t = NormedSpace.exp ((Complex.I * (t : ℂ)) • AdjMat V G) := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  unfold Umat
  refine tsum_congr fun k => ?_
  rw [smul_pow, smul_smul, div_eq_mul_inv, mul_comm]

private theorem seriesReindex (e : G ≃g H) (t : ℝ) (i j : V) :
    Umat W H t (e i) (e j) = Umat V G t i j := by
  let r := Matrix.reindexAlgEquiv ℂ ℂ e.toEquiv.symm
  have rel : r (AdjMat W H) = AdjMat V G := by
    ext x y
    change AdjMat W H (e x) (e y) = AdjMat V G x y
    simp only [AdjMat, e.map_adj_iff]
  have total : r (Umat W H t) = Umat V G t := by
    unfold Umat
    let f := r.toLinearEquiv.toContinuousLinearEquiv
    refine (f.map_tsum (f := fun k : ℕ =>
      ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (AdjMat W H) ^ k)).trans ?_
    refine tsum_congr fun k => ?_
    change r (((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (AdjMat W H) ^ k) = _
    rw [map_smul, map_pow, rel]
  exact congrArg (fun M : Matrix V V ℂ => M i j) total

private theorem entryForm (G : SimpleGraph V) (u v : V) (t : ℝ) :
    PSTAt V G u v t ↔
      ∃ z : ℂ, ∀ i : V, Umat V G t i u = if i = v then z else 0 := by
  simp only [PSTAt, eVec, Matrix.mulVec_single_one, funext_iff, Matrix.col_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private theorem moveTransfer (e : G ≃g H) {t : ℝ} {u v : V}
    (h : PSTAt V G u v t) : PSTAt W H (e u) (e v) t := by
  obtain ⟨z,hz⟩ := (entryForm G u v t).mp h
  refine (entryForm H _ _ t).mpr ⟨z, fun i => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective i
  simp only [seriesReindex e, hz, e.injective.eq_iff]

private theorem negSeries (G : SimpleGraph V) (t : ℝ) (i j : V) :
    Umat V G (-t) i j = star (Umat V G t i j) := by
  let A := (Complex.I * (t : ℂ)) • AdjMat V G
  have he : (Complex.I * ((-t : ℝ) : ℂ)) • AdjMat V G = (A.conjTranspose).transpose := by
    ext i j
    by_cases h : G.Adj i j <;> simp [A,AdjMat,Complex.star_def,h]
  rw [seriesEq, seriesEq, he, Matrix.exp_transpose, Matrix.exp_conjTranspose]
  rfl

private theorem negTime {t : ℝ} {u v : V} (h : PSTAt V G u v t) :
    PSTAt V G u v (-t) := by
  obtain ⟨z,hz⟩ := (entryForm G u v t).mp h
  refine (entryForm G _ _ _).mpr ⟨star z,fun i => ?_⟩
  simp [negSeries, hz, apply_ite star]

private theorem finTransfer {n : ℕ} (X : SimpleGraph (Fin n)) (t : ℝ) :
    HasPSTAt X t ↔ ∃ u v, u ≠ v ∧ PSTAt (Fin n) X u v t := by
  have he : Umat (Fin n) X t = transitionMatrix X t := by
    rw [seriesEq]
    rfl
  simp only [HasPSTAt, PSTAt, eVec, he]

private theorem transferAny {n : ℕ} (X : SimpleGraph (Fin n)) :
    (∃ t, HasPSTAt X t) ↔ PST (Fin n) X := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨u,v,hne,hp⟩ := (finTransfer X t).mp h
    rcases le_total 0 t with ht | ht
    · exact ⟨u,v,t,hne,ht,hp⟩
    · exact ⟨u,v,-t,hne,neg_nonneg.mpr ht,negTime hp⟩
  · rintro ⟨u,v,t,hne,_,hp⟩
    exact ⟨t,(finTransfer X t).mpr ⟨u,v,hne,hp⟩⟩

private theorem regularIff (G : SimpleGraph V) :
    IsDistRegDiam2 V G ↔ ∃ b c, IsDistanceRegular G 2 b c := by
  constructor
  · rintro ⟨hc,hd,hw,b,c,h⟩
    refine ⟨b,c,hc,⟨hd,hw⟩,?_,?_⟩
    · intro i _ u v e
      simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_setOf] using (h u v i e).2
    · intro i hi _ u v e
      have q : ∀ k : ℕ, k + 1 = i ↔ k = i - 1 := fun k => by omega
      simpa only [q,Set.ncard_eq_toFinset_card', Set.toFinset_setOf] using (h u v i e).1
  · rintro ⟨b,c,hc,⟨hd,hw⟩,hb,ha⟩
    refine ⟨hc,hd,hw,b,fun k => if k = 0 then 0 else c k,?_⟩
    intro u v i e
    have hle : i ≤ 2 := e ▸ hd u v
    constructor
    · by_cases hi : i = 0
      · simp [hi]
      have q : ∀ k : ℕ, k + 1 = i ↔ k = i - 1 := fun k => by omega
      simp only [hi,if_false,q,Set.ncard_eq_toFinset_card',Set.toFinset_setOf]
      exact ha i (by omega) hle u v e
    · simpa only [Set.ncard_eq_toFinset_card',Set.toFinset_setOf] using hb i hle u v e

private theorem transportRegular (e : G ≃g H) (h : IsDistRegDiam2 V G) :
    IsDistRegDiam2 W H := by
  obtain ⟨hc,hd,⟨a,b,hw⟩,B,C,hc'⟩ := h
  refine ⟨e.connected_iff.mp hc,?_,⟨e a,e b,(e.dist_eq a b).trans hw⟩,B,C,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [e.dist_eq]
    exact hd u v
  intro x y i he
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  rw [e.dist_eq] at he
  obtain ⟨ha,hb⟩ := hc' u v i he
  rw [← ha, ← hb]
  constructor <;> symm <;> apply Set.ncard_congr' <;>
    apply Equiv.subtypeEquiv e.toEquiv <;> intro z <;>
    simp only [Set.mem_setOf_eq, show e.toEquiv z = e z from rfl, e.dist_eq, e.map_adj_iff]

private theorem boolAdj (m : ℕ) (u v : Fin m × Bool) :
    (CompDisjK2 m).Adj u v ↔ u.1 ≠ v.1 := by
  rw [CompDisjK2,SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id Ne.symm, fun h => ⟨fun e => h (congrArg Prod.fst e), Or.inl h⟩⟩

private theorem pairIso (m : ℕ) :
    Nonempty ((disjointUnionK2 m)ᶜ ≃g CompDisjK2 m) := by
  refine ⟨⟨Equiv.prodCongr (Equiv.refl _) finTwoEquiv,?_⟩⟩
  intro x y
  rw [boolAdj,SimpleGraph.compl_adj]
  change x.1 ≠ y.1 ↔ (x ≠ y ∧ ¬(x.1 = y.1 ∧ x.2 ≠ y.2))
  constructor
  · exact fun h => ⟨fun e => h (congrArg Prod.fst e),fun k => h k.1⟩
  · exact fun h e => h.2 ⟨e,fun q => h.1 (Prod.ext e q)⟩

private theorem repackage (e : G ≃g H) :
    (∃ m : ℕ, Even m ∧ Nonempty (H ≃g (disjointUnionK2 m)ᶜ)) ↔
    (∃ m : ℕ, Even m ∧ Nonempty (G ≃g CompDisjK2 m)) := by
  constructor
  · rintro ⟨m,hm,⟨f⟩⟩
    obtain ⟨k⟩ := pairIso m
    exact ⟨m,hm,⟨k.comp (f.comp e)⟩⟩
  · rintro ⟨m,hm,⟨f⟩⟩
    obtain ⟨k⟩ := pairIso m
    exact ⟨m,hm,⟨k.symm.comp (f.comp e.symm)⟩⟩

private theorem moveStart {m : ℕ} (k : G ≃g CompDisjK2 m) (x u : V) :
    ∃ e : G ≃g G, e x = u := by
  let a := Equiv.swap (k x).1 (k u).1
  let b := Equiv.swap (k x).2 (k u).2
  let σ : CompDisjK2 m ≃g CompDisjK2 m :=
    ⟨Equiv.prodCongr a b, by
      intro p q
      rw [boolAdj,boolAdj]
      exact not_congr (a.injective.eq_iff)⟩
  have he : σ (k x) = k u := by
    change (a (k x).1, b (k x).2) = k u
    simp [a,b]
  refine ⟨k.symm.comp (σ.comp k),?_⟩
  change k.symm (σ (k x)) = u
  rw [he]
  exact RelIso.symm_apply_apply k u

private theorem transportPST (e : G ≃g H) : PST V G → PST W H := by
  rintro ⟨x,y,t,ne,ht,htf⟩
  exact ⟨e x,e y,t,e.injective.ne ne,ht,moveTransfer e htf⟩

theorem solution : Audit.A3528.claim_10 ↔ Audit.A3528s10.claim_1 := by
  constructor
  · intro h T ft dt X hr
    let n := Fintype.card T
    let Y := X.map (Fintype.equivFin T)
    let e : X ≃g Y := SimpleGraph.Iso.map (Fintype.equivFin T) X
    obtain ⟨b,c,hbc⟩ := (regularIff Y).mp (transportRegular e hr)
    obtain ⟨hi,ht⟩ := h n Y b c hbc
    constructor
    · exact (show PST T X ↔ PST (Fin n) Y from
        ⟨transportPST e,transportPST e.symm⟩).trans
          ((transferAny Y).symm.trans (hi.trans (repackage e)))
    · intro hm u
      obtain ⟨i,j,ne,hij⟩ := (finTransfer Y _).mp (ht ((repackage e).mpr hm))
      obtain ⟨m,_,⟨k⟩⟩ := hm
      obtain ⟨g,hg⟩ := moveStart k (e.symm i) u
      subst u
      exact ⟨g (e.symm j), g.injective.ne (e.symm.injective.ne ne),
        moveTransfer g (moveTransfer e.symm hij)⟩
  · intro h n X b c hbc
    obtain ⟨hi,ht⟩ := h (Fin n) X ((regularIff X).mpr ⟨b,c,hbc⟩)
    have hm := repackage (SimpleGraph.Iso.refl : X ≃g X)
    constructor
    · exact (transferAny X).trans (hi.trans hm.symm)
    · intro hs
      obtain ⟨u,_,_⟩ := hbc.2.1.2
      obtain ⟨v,hne,hp⟩ := ht (hm.mp hs) u
      exact (finTransfer X _).mpr ⟨u,v,hne,hp⟩

end Sub.S3528s10
