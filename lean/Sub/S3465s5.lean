import Mathlib
import Audit.A3465
import Audit.A3465s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s5

open Audit.A3465 Audit.A3465s5

universe u v

theorem dens_map {A : Type u} {B : Type v} (e : A ≃ B)
    (F : SimpleGraph A) (H : SimpleGraph B)
    (he : ∀ a b, F.Adj a b ↔ H.Adj (e a) (e b)) (S T : Finset A) :
    pairDensity H (S.map e.toEmbedding) (T.map e.toEmbedding) = pairDensity F S T := by
  classical
  have hc : pairEdges F S T = pairEdges H (S.map e.toEmbedding) (T.map e.toEmbedding) := by
    unfold pairEdges
    refine Finset.card_bij (fun a _ => (e a.1, e a.2)) ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_map_equiv,
        e.symm_apply_apply, ← he] using h
    · intro a _ b _ h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
    · rintro ⟨x,y⟩ h
      refine ⟨(e.symm x, e.symm y), ?_, by simp⟩
      simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_map_equiv,
        he, e.apply_symm_apply] using h
  simp only [pairDensity, Finset.card_map, hc]

theorem regular_map {A : Type u} {B : Type v} (e : A ≃ B)
    (F : SimpleGraph A) (H : SimpleGraph B)
    (he : ∀ a b, F.Adj a b ↔ H.Adj (e a) (e b)) (ε : ℝ) (S T : Finset A) :
    isEpsRegular H ε (S.map e.toEmbedding) (T.map e.toEmbedding) ↔ isEpsRegular F ε S T := by
  have surj (Z : Finset B) : ∃ Z' : Finset A, Z'.map e.toEmbedding = Z := by
    refine ⟨Z.map e.symm.toEmbedding, ?_⟩
    ext z
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, e.apply_symm_apply]
  simp only [isEpsRegular, Finset.map_nonempty, Finset.card_map]
  constructor
  · rintro ⟨a,b,c,h⟩
    refine ⟨a,b,c,?_⟩
    intro X hx Y hy
    simpa only [Finset.card_map, dens_map e F H he] using
      h (X.map e.toEmbedding) (Finset.map_subset_map.mpr hx)
        (Y.map e.toEmbedding) (Finset.map_subset_map.mpr hy)
  · rintro ⟨a,b,c,h⟩
    refine ⟨a,b,c,?_⟩
    intro X hx Y hy
    obtain ⟨X',rfl⟩ := surj X
    obtain ⟨Y',rfl⟩ := surj Y
    simpa only [Finset.card_map, dens_map e F H he] using
      h X' (Finset.map_subset_map.mp hx) Y' (Finset.map_subset_map.mp hy)


theorem edens {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :
    edgeDensity n G X Y = pairDensity G X Y := by
  classical
  have hc : pairEdges G X Y = edgeCount n G X Y := by
    unfold pairEdges
    rw [Finset.card_filter, Finset.sum_product]
    rfl
  simp only [pairDensity, edgeDensity, hc]

theorem ereg {n : ℕ} (G : SimpleGraph (Fin n)) {ε : ℝ} (he : 0 < ε)
    (X Y : Finset (Fin n)) :
    epsilonRegular n G ε X Y ↔ isEpsRegular G ε X Y := by
  simp only [epsilonRegular, isEpsRegular, edens, he, true_and]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,fun U hu T ht => h U T hu ht⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,fun U T hu ht => h U hu T ht⟩

def good {V : Type} {m : ℕ} (G : SimpleGraph V)
    (ε : ℝ) (P W : Fin m → Finset V) (i j : Fin m) : Prop :=
  isEpsRegular G ε (P i) (P j) ∧ isEpsRegular G ε (W i) (P j) ∧
  isEpsRegular G ε (W i) (W j) ∧
  |pairDensity G (W i) (P j) - pairDensity G (P i) (P j)| ≤ ε ∧
  |pairDensity G (W i) (W j) - pairDensity G (P i) (P j)| ≤ ε

theorem good_iff {n m : ℕ} (G : SimpleGraph (Fin n)) {ε : ℝ} (he : 0 < ε)
    (P W : Fin m → Finset (Fin n)) (i j : Fin m) :
    regularPairCondition n m G ε P W i j ↔ good G ε P W i j := by
  simp only [regularPairCondition, good, ereg G he, edens]

theorem part_unique {V : Type} [Fintype V] [DecidableEq V]
    {m : ℕ} (P : Fin m → Finset V) :
    Audit.A3465.isEquitablePartition m P ↔
      (∀ v : V, ∃! i : Fin m, v ∈ P i) ∧
      (∀ i j : Fin m, (P i).card ≤ (P j).card + 1) := by
  constructor
  · rintro ⟨hd,hc,h⟩
    refine ⟨fun v => ?_,h⟩
    have hv : v ∈ Finset.univ.biUnion P := hc.symm ▸ Finset.mem_univ v
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
    exact ⟨i,hi,fun j hj => by
      by_contra hji
      exact Finset.disjoint_left.mp (hd hji) hj hi⟩
  · rintro ⟨hc,h⟩
    refine ⟨?_,?_,h⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro v hi hj
      exact hij ((hc v).unique hi hj)
    · ext v
      obtain ⟨i,hi,_⟩ := hc v
      exact iff_of_true (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩) (Finset.mem_univ _)

theorem solution : Audit.A3465.claim_5 ↔ Audit.A3465s5.claim_1 := by
  classical
  constructor
  · intro h ε m₀ he he'
    obtain ⟨M,hM⟩ := h ε he he' m₀
    refine ⟨M, ?_⟩
    intro n hn G
    obtain ⟨m,P,W,hlo,hhi,hpart,hw,hbad⟩ :=
      hM (Fin n) G (by simpa using hn)
    refine ⟨m,hlo,hhi,P,W,⟨?_,(part_unique P).mp hpart⟩,
      fun i => (hw i).1,fun i => (ereg G he _ _).mpr (hw i).2,?_⟩
    · exact fun i => Finset.Nonempty.mono (hw i).1 (hw i).2.2.1
    · intro S hs
      apply le_trans _ hbad
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hne,hnot⟩ := hs p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _,Finset.mem_univ _,hne⟩,
        fun hg => hnot ((good_iff G he P W _ _).mpr hg)⟩
  · intro h ε he he' m₀
    obtain ⟨M,hM⟩ := h ε m₀ he he'
    refine ⟨M,?_⟩
    intro V f d G hn
    let e := (Fintype.equivFin V).symm
    let F := G.comap e
    have rel (i j : Fin (Fintype.card V)) : F.Adj i j ↔ G.Adj (e i) (e j) := Iff.rfl
    obtain ⟨m,hlo,hhi,P,W,hpart,hw,hr,hbad⟩ := hM _ hn F
    refine ⟨m,fun i => (P i).map e.toEmbedding,fun i => (W i).map e.toEmbedding,
      hlo,hhi,(part_unique _).mpr ?_,?_,?_⟩
    · constructor
      · intro v
        simpa only [Finset.mem_map_equiv] using hpart.2.1 (e.symm v)
      · simpa only [Finset.card_map] using hpart.2.2
    · intro i
      exact ⟨Finset.map_subset_map.mpr (hw i),
        (regular_map e F G rel ε _ _).mpr ((ereg F he _ _).mp (hr i))⟩
    · apply hbad
      intro p hp
      obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hp
      refine ⟨(Finset.mem_offDiag.mp hm).2.2,fun hgood => hg ?_⟩
      simp only [regular_map e F G rel, dens_map e F G rel]
      exact (good_iff F he P W _ _).mp hgood

end Sub.S3465s5
