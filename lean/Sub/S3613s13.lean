import Mathlib
import Audit.A3613
import Audit.A3613s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s13

open Audit.A3613 Audit.A3613s13 Finset
open scoped Classical

private theorem degreeEq {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : deg G u = G.degree u := by
  have eq : (univ.filter fun v => G.Adj u v) = G.neighborFinset u := by
    ext v
    simp
  unfold deg
  trans ∑ _ ∈ G.neighborFinset u,(1 : ℕ)
  · rw [← eq,sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases e : G.Adj u v <;> simp [e]
  · simp

private theorem regular {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    Reg G d ↔ G.IsRegularOfDegree d := by
  unfold Reg SimpleGraph.IsRegularOfDegree
  simp only [degreeEq]


universe u

private theorem regAcross {V : Type} [Fintype V] {G : SimpleGraph V}
    {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (d : ℕ) : Reg G d ↔ H.IsRegularOfDegree d := by
  rw [regular]
  constructor
  · intro h w
    obtain ⟨v,rfl⟩ := e.surjective w
    exact (e.degree_eq v).trans (h v)
  · intro h v
    exact (e.degree_eq v).symm.trans (h (e v))

private theorem countAcross {V : Type} [Fintype V] {G : SimpleGraph V}
    {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : nIS G = numOfIndepSets H := by
  unfold nIS numOfIndepSets
  let t (a : V → Bool) := univ.filter (fun v => a v = true)
  refine card_bij (fun f _ => (t f).image e) ?_ ?_ ?_
  · intro f hf
    have good := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    intro i hi j hj adj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact good a b (e.map_adj_iff.mp adj) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  · intro f _ g _ eq
    have h := image_injective e.injective eq
    funext v
    apply Bool.eq_iff_iff.mpr
    simpa [t] using Finset.ext_iff.mp h v
  · intro s hs
    have good := (mem_filter.mp hs).2
    let f := fun i => decide (e i ∈ s)
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro i j adj u v
      exact good _ (of_decide_eq_true u) _ (of_decide_eq_true v) (e.map_adj_iff.mpr adj)
    · ext i
      rw [mem_image]
      constructor
      · rintro ⟨a,h,rfl⟩
        exact of_decide_eq_true (mem_filter.mp h).2
      · intro hi
        obtain ⟨a,rfl⟩ := e.surjective i
        exact ⟨a,mem_filter.mpr ⟨mem_univ _,decide_eq_true hi⟩,rfl⟩

private theorem baseEq (d : ℕ) : nIS (completeB d) = numOfIndepSets (completeBipartiteKdd d) := by
  have h : completeB d = completeBipartiteKdd d := by
    ext x y
    rw [completeBipartiteKdd,SimpleGraph.fromRel_adj]
    cases x <;> cases y <;> simp [completeB,crossG]
  rw [h]
  exact countAcross SimpleGraph.Iso.refl

theorem solution : Audit.A3613.claim_13 ↔ Audit.A3613s13.claim_1.{u} := by
  constructor
  · intro a d N hd W _ _ H _ hn reg
    let p : Fin N ≃ W := (Fintype.equivFinOfCardEq hn).symm
    let G := H.comap p
    let e : G ≃g H := SimpleGraph.Iso.comap p H
    have h := a (Fin N) G d hd ((regAcross e d).mpr reg)
    rw [countAcross e,baseEq,Fintype.card_fin] at h
    exact h
  · intro a V _ G d hd reg
    let p : ULift.{u} V ≃ V := Equiv.ulift
    let H := G.comap p
    let e : G ≃g H := (SimpleGraph.Iso.comap p G).symm
    have h := a d (Fintype.card V) hd (ULift.{u} V) H (Fintype.card_congr p)
      ((regAcross e d).mp reg)
    rw [countAcross e,baseEq]
    exact h

end Sub.S3613s13
