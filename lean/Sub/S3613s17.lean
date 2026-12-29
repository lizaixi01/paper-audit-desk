import Mathlib
import Audit.A3613
import Audit.A3613s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s17

open Audit.A3613 Audit.A3613s17 Finset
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
    {W : Type u} [Fintype W] {H : SimpleGraph W}
    (e : G ≃g H) : nIS G = granvilleI H := by
  unfold nIS granvilleI granvilleIndepSets
  let t (a : V → Bool) := univ.filter (fun v => a v = true)
  refine card_bij (fun f _ => (t f).image e) ?_ ?_ ?_
  · intro f hf
    have good := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨by simp,?_⟩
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

private theorem boundAll {V : Type} [Fintype V] (G : SimpleGraph V) :
    (nIS G : ℝ) ≤ (2 : ℝ) ^ (Fintype.card V : ℝ) := by
  have h : nIS G ≤ 2 ^ Fintype.card V := by
    simpa [nIS,Fintype.card_fun] using
      (card_le_univ (univ.filter (Stable G)))
  rw [Real.rpow_natCast]
  exact_mod_cast h

theorem solution : Audit.A3613.claim_17 ↔ Audit.A3613s17.claim_1 := by
  constructor
  · rintro ⟨e,lim,b⟩
    let u (d : ℕ) : ℝ := if d = 0 then 1/2 else e d
    have same : Filter.EventuallyEq Filter.atTop e u :=
      (Filter.eventually_ne_atTop 0).mono (fun i hi => by simp [u,hi])
    refine ⟨u,lim.congr' same,?_⟩
    intro d N G _ h
    rw [← countAcross (G := G) SimpleGraph.Iso.refl]
    by_cases z : d = 0
    · rw [z]
      have p := boundAll G
      rw [Fintype.card_fin] at p
      have u0 : (1/2:ℝ) + u 0 = 1 := by norm_num [u]
      rw [u0,one_mul]
      exact p
    · have reg : Reg G d := (regular G d).mpr h
      have p := b (Fin N) G d (Nat.pos_of_ne_zero z) reg
      simpa only [u,ite_eq_right z,Fintype.card_fin] using p
  · rintro ⟨e,lim,b⟩
    refine ⟨e,lim,?_⟩
    intro V _ G d hd h
    let p : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let H := G.comap p
    let f : G ≃g H := (SimpleGraph.Iso.comap p G).symm
    rw [countAcross f]
    exact b d _ H ((regAcross f d).mp h)

end Sub.S3613s17
