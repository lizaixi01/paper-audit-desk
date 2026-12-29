import Mathlib
import Audit.A3528
import Audit.A3528s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s6

open Audit.A3528 Audit.A3528s6 SimpleGraph Matrix
open Classical
universe u v
private def PSTAt (V : Type*) [Fintype V] [DecidableEq V] (X : SimpleGraph V) (i j : V) (t : ℝ) : Prop :=
  ∃ z : ℂ, (quantumWalk X t).mulVec (Pi.single i 1) = z • (Pi.single j 1)
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

private theorem seriesEq (G : SimpleGraph V) (t : ℝ) :
    quantumWalk G t = NormedSpace.exp ((Complex.I * (t : ℂ)) • graphAdjMatrix G) := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  unfold quantumWalk
  refine tsum_congr fun k => ?_
  rw [smul_pow, smul_smul, div_eq_mul_inv, mul_comm]

private theorem seriesReindex (e : G ≃g H) (t : ℝ) (i j : V) :
    quantumWalk H t (e i) (e j) = quantumWalk G t i j := by
  let r := Matrix.reindexAlgEquiv ℂ ℂ e.toEquiv.symm
  have rel : r (graphAdjMatrix H) = graphAdjMatrix G := by
    ext x y
    change graphAdjMatrix H (e x) (e y) = graphAdjMatrix G x y
    simp only [graphAdjMatrix, Matrix.of_apply, e.map_adj_iff]
  have total : r (quantumWalk H t) = quantumWalk G t := by
    unfold quantumWalk
    let f := r.toLinearEquiv.toContinuousLinearEquiv
    refine (f.map_tsum (f := fun k : ℕ =>
      ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (graphAdjMatrix H) ^ k)).trans ?_
    refine tsum_congr fun k => ?_
    change r (((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (graphAdjMatrix H) ^ k) = _
    rw [map_smul, map_pow, rel]
  exact congrArg (fun M : Matrix V V ℂ => M i j) total

private theorem entryForm (G : SimpleGraph V) (u v : V) (t : ℝ) :
    PSTAt V G u v t ↔
      ∃ z : ℂ, ∀ i : V, quantumWalk G t i u = if i = v then z else 0 := by
  simp only [PSTAt, Matrix.mulVec_single_one, funext_iff, Matrix.col_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private theorem moveTransfer (e : G ≃g H) {t : ℝ} {u v : V}
    (h : PSTAt V G u v t) : PSTAt W H (e u) (e v) t := by
  obtain ⟨z,hz⟩ := (entryForm G u v t).mp h
  refine (entryForm H _ _ t).mpr ⟨z, fun i => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective i
  simp only [seriesReindex e, hz, e.injective.eq_iff]

private theorem negSeries (G : SimpleGraph V) (t : ℝ) (i j : V) :
    quantumWalk G (-t) i j = star (quantumWalk G t i j) := by
  let A := (Complex.I * (t : ℂ)) • graphAdjMatrix G
  have he : (Complex.I * ((-t : ℝ) : ℂ)) • graphAdjMatrix G = (A.conjTranspose).transpose := by
    ext i j
    by_cases h : G.Adj i j <;> simp [A,graphAdjMatrix,h]
  rw [seriesEq, seriesEq, he, Matrix.exp_transpose, Matrix.exp_conjTranspose]
  rfl

private theorem negTime {t : ℝ} {u v : V} (h : PSTAt V G u v t) :
    PSTAt V G u v (-t) := by
  obtain ⟨z,hz⟩ := (entryForm G u v t).mp h
  refine (entryForm G _ _ _).mpr ⟨star z,fun i => ?_⟩
  simp [negSeries, hz, apply_ite star]

private theorem finTransfer {n : ℕ} (X : SimpleGraph (Fin n)) (t : ℝ) :
    HasPSTAt X t ↔ ∃ u v, u ≠ v ∧ PSTAt (Fin n) X u v t := by
  have he : quantumWalk X t = transitionMatrix X t := by
    rw [seriesEq]
    rfl
  simp only [HasPSTAt, PSTAt, he]

private theorem transferAny {n : ℕ} (X : SimpleGraph (Fin n)) :
    (∃ t, HasPSTAt X t) ↔ AdmitsPerfectStateTransfer X := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨u,v,hne,hp⟩ := (finTransfer X t).mp h
    rcases le_total 0 t with ht | ht
    · exact ⟨u,v,hne,t,ht,hp⟩
    · exact ⟨u,v,hne,-t,neg_nonneg.mpr ht,negTime hp⟩
  · rintro ⟨u,v,hne,t,_,hp⟩
    exact ⟨t,(finTransfer X t).mpr ⟨u,v,hne,hp⟩⟩

private theorem movePST (e : G ≃g H) : AdmitsPerfectStateTransfer G → AdmitsPerfectStateTransfer H := by
  rintro ⟨x,y,ne,t,ht,hp⟩
  exact ⟨e x,e y,e.injective.ne ne,t,ht,moveTransfer e (u := x) (v := y) (t := t) hp⟩

private theorem fullDiameter {n c : ℕ} (h : IsDistanceRegularCoverKn G n c) :
    ∀ x y, G.dist x y ≤ 3 := by
  have step : ∀ {x y : V} (_ : G.Walk x y), G.dist y x ≤ 3 := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x v y edge p ih =>
      have q : G.dist y x ≤ G.dist y v + G.dist v x := h.2.1.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge.symm] at q
      by_contra! bad
      have hv : G.dist y v = 3 := by omega
      have hz := (h.2.2.2 y v 3 hv).2
      have empty := Finset.card_eq_zero.mp hz
      apply Finset.filter_eq_empty_iff.mp empty (Finset.mem_univ x)
      exact ⟨edge.symm,by omega⟩
  intro x y
  obtain ⟨w⟩ := h.2.1 y x
  exact step w

private theorem standardCover (G : SimpleGraph V) (n c : ℕ) :
    IsDRCoverOfComplete G n 2 c ↔
    IsRFoldCoverOfComplete G n 2 ∧ IsDistanceRegular G 3 (coverB n c) (coverC n c) := by
  unfold IsDRCoverOfComplete IsDistanceRegular
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr
  · constructor <;> intro h i hi a b he <;>
      specialize h i hi a b he <;> interval_cases i <;>
      simpa [coverB] using h
  · constructor <;> intro h i h₁ h₂ a b he <;>
      specialize h i h₁ h₂ a b he <;> interval_cases i <;>
      simpa [coverC] using h

private theorem sameCover (G : SimpleGraph V) (n c : ℕ) :
    IsDistanceRegularCoverKn G n c ↔ IsDRCoverOfComplete G n 2 c := by
  rw [standardCover]
  have plus : ∀ a b : ℕ, (a : ℤ) = (b : ℤ) + 1 ↔ a = b + 1 := fun a b => by omega
  have minus : ∀ b : ℕ, 1 ≤ b → ∀ a : ℕ, (a : ℤ) = (b : ℤ) - 1 ↔ a = b - 1 :=
    fun b hb a => by omega
  constructor
  · intro h
    have d := fullDiameter h
    obtain ⟨⟨π,_,hp,hn,hl⟩,hc,hd,h⟩ := h
    refine ⟨⟨π,hp,hn,hl⟩,hc,⟨d,hd⟩,?_,?_⟩
    · intro i _ u v e
      simpa only [plus] using (h u v i e).2
    · intro i hi _ u v e
      simpa only [minus i hi] using (h u v i e).1
  · rintro ⟨⟨π,hp,hn,hl⟩,hc,⟨d,hd⟩,hb,ha⟩
    refine ⟨⟨π,?_,hp,hn,hl⟩,hc,hd,?_⟩
    · intro i
      obtain ⟨x,hx⟩ := Finset.card_pos.mp ((hp i).symm ▸ (by decide : 0 < (2 : ℕ)))
      exact ⟨x,(Finset.mem_filter.mp hx).2⟩
    · intro u v i e
      have hi : i ≤ 3 := e ▸ d u v
      constructor
      · by_cases h0 : 1 ≤ i
        · simpa only [minus i h0] using ha i h0 hi u v e
        have hz : i = 0 := by omega
        simp [hz,coverC]
      · simpa only [plus] using hb i hi u v e

private theorem relabelCount (e : G ≃g H) {p : V → Prop} {q : W → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x ↔ q (e x)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ (fun x _ y _ he => e.injective he) ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).mp (Finset.mem_filter.mp hx).2⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).mpr (Finset.mem_filter.mp hy).2⟩,rfl⟩

private theorem moveCover (e : G ≃g H) {n c : ℕ}
    (h : IsDistanceRegularCoverKn G n c) : IsDistanceRegularCoverKn H n c := by
  obtain ⟨⟨π,hps,hp,hn,hl⟩,hc,⟨x,y,hxy⟩,hd⟩ := h
  let lab : W → Fin n := π ∘ e.symm
  have hlab : ∀ u, lab (e u) = π u := fun u => congrArg π (RelIso.symm_apply_apply e u)
  refine ⟨⟨lab,?_,?_,?_,?_⟩,e.connected_iff.mp hc,⟨e x,e y,(e.dist_eq x y).trans hxy⟩,?_⟩
  · exact hps.comp e.symm.surjective
  · intro i
    rw [← hp i]
    symm
    apply relabelCount e
    intro u
    rw [hlab]
  · intro i j hij h
    exact hn _ _ hij (e.symm.map_adj_iff.mpr h)
  · intro i j ne u hu
    obtain ⟨v,rfl⟩ := e.surjective u
    rw [hlab] at hu
    refine (Equiv.existsUnique_congr e.toEquiv ?_).mp (hl i j ne v hu)
    intro z
    change (π z = j ∧ G.Adj v z) ↔ (lab (e z) = j ∧ H.Adj (e v) (e z))
    rw [hlab,e.map_adj_iff]
  · intro u v i hdist
    obtain ⟨a,rfl⟩ := e.surjective u
    obtain ⟨b,rfl⟩ := e.surjective v
    rw [e.dist_eq] at hdist
    obtain ⟨l,r⟩ := hd a b i hdist
    rw [← l,← r]
    constructor <;> symm <;> apply relabelCount e <;> intro z <;> rw [e.map_adj_iff,e.dist_eq]

theorem solution : Audit.A3528.claim_6 ↔ Audit.A3528s6.claim_1.{u} := by
  constructor
  · intro h T ft dt X n c hc hd hp
    let Y := X.map (Fintype.equivFin T)
    let e : X ≃g Y := SimpleGraph.Iso.map (Fintype.equivFin T) X
    have hy := (sameCover Y n c).mp (moveCover e hc)
    obtain ⟨t,ht⟩ := (transferAny Y).mpr (movePST e hp)
    exact h _ n c Y hy hd t ht
  · intro h m n c X hc hd t ht
    let Y := X.map (Equiv.ulift.{u} (α := Fin m)).symm
    let e : X ≃g Y := SimpleGraph.Iso.map (Equiv.ulift.{u} (α := Fin m)).symm X
    have hy := moveCover e ((sameCover X n c).mpr hc)
    exact h _ Y n c hy hd (movePST e ((transferAny X).mp ⟨t,ht⟩))

end Sub.S3528s6
