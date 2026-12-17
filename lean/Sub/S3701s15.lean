import Mathlib
import Audit.A3701
import Audit.A3701s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3701s15

open Finset

private theorem neighbors_agree {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V) :
    Audit.A3701s15.neighbors G S v = Audit.A3701.nb G S v := by
  classical
  ext u
  exact mem_filter.trans mem_filter.symm

private theorem valence_agrees {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V) :
    Audit.A3701s15.valenceIn G S v = Audit.A3701.deg G S v := by
  rw [Audit.A3701s15.valenceIn, neighbors_agree, Audit.A3701.deg]

private theorem away_agrees {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) :
    Audit.A3701s15.away G w = Audit.A3701.restV G univ w := by
  classical
  unfold Audit.A3701s15.away Audit.A3701.restV Audit.A3701.closedN Audit.A3701.nb
  ext v
  rw [mem_filter,mem_sdiff,mem_insert]
  constructor
  · intro ⟨hv,hw,ha⟩
    refine ⟨hv,?_⟩
    intro h
    rcases h with h | h
    · exact hw h
    · exact ha (mem_filter.mp h).2
  · intro ⟨hv,h⟩
    exact ⟨hv,fun hw => h (Or.inl hw), fun ha => h (Or.inr (mem_filter.mpr ⟨hv,ha⟩))⟩

private theorem two_agrees {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) :
    Audit.A3701s15.twoAway G w = Audit.A3701.layer2 G univ w := by
  classical
  unfold Audit.A3701s15.twoAway Audit.A3701.layer2
  rw [away_agrees]
  ext v
  rw [mem_filter,mem_filter]
  constructor
  · intro ⟨hv,u,hwu,huv⟩
    exact ⟨hv,u,mem_filter.mpr ⟨mem_univ u,hwu⟩,huv.symm⟩
  · intro ⟨hv,u,hu,hvu⟩
    exact ⟨hv,u,(mem_filter.mp hu).2,hvu.symm⟩

private theorem factor_agrees (p d : ℝ) : Audit.A3701s15.factor p d = Audit.A3701.rootL p d := by
  unfold Audit.A3701s15.factor Audit.A3701.rootL
  rw [one_div, add_comm 1 _, mul_comm p d]
  rfl

private theorem max_agrees {V : Type} [Fintype V] (G : SimpleGraph V) (w : V) :
    Audit.A3701.maximumAt G univ w ↔ ∀ v, Audit.A3701s15.valenceIn G univ v ≤ Audit.A3701s15.valenceIn G univ w := by
  constructor
  · intro h v
    rw [valence_agrees,valence_agrees]
    exact h.2 v (mem_univ v)
  · intro h
    refine ⟨mem_univ w,?_⟩
    intro v _
    rw [← valence_agrees,← valence_agrees]
    exact h v

private theorem neighbor_products {V : Type} [Fintype V] (G : SimpleGraph V) (w : V) (p : ℝ) :
    (∏ v ∈ Audit.A3701s15.neighbors G univ w, Audit.A3701s15.factor p (Audit.A3701s15.valenceIn G univ v)) =
      Audit.A3701.afterL G univ w p := by
  rw [neighbors_agree,Audit.A3701.afterL]
  apply Finset.prod_congr rfl
  intro v _
  rw [factor_agrees,valence_agrees]

private theorem ratio_products {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (p : ℝ) :
    (∏ v ∈ Audit.A3701s15.twoAway G w,
        Audit.A3701s15.factor p (Audit.A3701s15.valenceIn G (Audit.A3701s15.away G w) v + 1) /
        Audit.A3701s15.factor p (Audit.A3701s15.valenceIn G univ v + 1)) =
      ∏ v ∈ Audit.A3701.layer2 G univ w,
        Audit.A3701.rootL p (Audit.A3701.deg G (Audit.A3701.restV G univ w) v + 1) /
        Audit.A3701.rootL p (Audit.A3701.deg G univ v + 1) := by
  rw [two_agrees]
  apply Finset.prod_congr rfl
  intro v _
  rw [factor_agrees,factor_agrees,valence_agrees,valence_agrees,away_agrees]

private theorem ineq_terms_agree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (p : ℝ) :
    (let R := Audit.A3701s15.away G w
     let B := Audit.A3701s15.twoAway G w
     let neighborProduct := ∏ v ∈ Audit.A3701s15.neighbors G univ w,
        Audit.A3701s15.factor p (Audit.A3701s15.valenceIn G univ v)
     neighborProduct + p * (∏ v ∈ B,
        Audit.A3701s15.factor p (Audit.A3701s15.valenceIn G R v + 1) /
        Audit.A3701s15.factor p (Audit.A3701s15.valenceIn G univ v + 1)) ≥
        Audit.A3701s15.factor p (Audit.A3701s15.valenceIn G univ w + 1) * neighborProduct) ↔
    (Audit.A3701.afterL G univ w p +
      p * (∏ v ∈ Audit.A3701.layer2 G univ w,
        Audit.A3701.rootL p (Audit.A3701.deg G (Audit.A3701.restV G univ w) v + 1) /
        Audit.A3701.rootL p (Audit.A3701.deg G univ v + 1)) ≥
        Audit.A3701.rootL p (Audit.A3701.deg G univ w + 1) * Audit.A3701.afterL G univ w p) := by
  dsimp only
  rw [neighbor_products,ratio_products,factor_agrees,valence_agrees]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3701.claim_15 ↔ Audit.A3701s15.claim_1 := by
  unfold Audit.A3701.claim_15 Audit.A3701s15.claim_1
  constructor
  · intro first V _ _ G w hconn hmax p hp
    exact (ineq_terms_agree G w p).mpr (first V G hconn w p ((max_agrees G w).mpr hmax) hp)
  · intro second V _ _ G hconn w p hmax hp
    exact (ineq_terms_agree G w p).mp (second V G w hconn ((max_agrees G w).mp hmax) p hp)

end Sub.S3701s15
