import Audit.A2546
import Audit.A2546s3
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9878

open Audit.A2546 Audit.A2546s3
open Metric

theorem oneBound {d : ℕ} {S : Set (E d)} (h : diam S = 1) : Bornology.IsBounded S := by
  by_contra h'
  exact zero_ne_one ((diam_eq_zero_of_unbounded h').symm.trans h)

theorem unitIff {d : ℕ} {S : Set (E d)} : diam S = 1 ↔ DiameterEqOne S := by
  constructor
  · intro h
    refine ⟨fun _ hx _ hy => (dist_le_diam_of_mem (oneBound h) hx hy).trans_eq h, ?_⟩
    intro ε hε
    by_contra he
    have hi : diam S ≤ max 0 (1 - ε) := by
      refine diam_le_of_forall_dist_le (le_max_left _ _) ?_
      intro x hx y hy
      exact le_trans (le_of_not_gt (fun hu => he ⟨x,hx,y,hy,hu⟩)) (le_max_right _ _)
    rw [h] at hi
    exact (not_le.mpr (max_lt zero_lt_one (sub_lt_self _ hε))) hi
  · rintro ⟨hu,hl⟩
    refine le_antisymm (diam_le_of_forall_dist_le zero_le_one hu) ?_
    by_contra! h
    obtain ⟨x,hx,y,hy,hxy⟩ := hl (1 - diam S) (sub_pos.mpr h)
    have hb : Bornology.IsBounded S := Metric.isBounded_iff.mpr ⟨1,hu⟩
    linarith [dist_le_diam_of_mem hb hx hy]

theorem unitHas {d : ℕ} {S : Set (E d)} (hs : DiameterEqOne S) : S.Nonempty := by
  obtain ⟨x,hx,_⟩ := hs.2 1 zero_lt_one
  exact ⟨x,hx⟩

theorem samePartition (d n : ℕ) : Enough d n ↔ HasDiamOnePartition d n := by
  constructor
  · intro h S hs
    have hu := unitIff.mpr hs
    obtain ⟨P,hP,_,hp⟩ := h S hu
    obtain ⟨a,ha⟩ := unitHas hs
    have get : ∀ x ∈ S, ∃ i, x ∈ P i := by
      rw [hP]
      exact fun _ hx => Set.mem_iUnion.mp hx
    have choice : ∀ x, ∃ i, x ∈ S → x ∈ P i := by
      intro x
      by_cases hx : x ∈ S
      · exact (get x hx).imp fun _ hi _ => hi
      · obtain ⟨i,_⟩ := get a ha
        exact ⟨i,fun hx' => (hx hx').elim⟩
    choose c hc using choice
    refine ⟨c,fun i => ⟨diam (P i),diam_nonneg,hp i,?_⟩⟩
    have hsub : P i ⊆ S := hP.symm ▸ Set.subset_iUnion P i
    intro x hx y hy
    exact dist_le_diam_of_mem ((oneBound hu).subset hsub)
      (show x ∈ P i from hx.2 ▸ hc x hx.1) (show y ∈ P i from hy.2 ▸ hc y hy.1)
  · intro h S hs
    obtain ⟨c,hc⟩ := h S (unitIff.mp hs)
    refine ⟨fun i => {x | x ∈ S ∧ c x = i}, ?_, ?_, ?_⟩
    · ext x
      simp
    · intro i j hij
      exact Set.disjoint_left.mpr fun _ h1 h2 => hij (h1.2.symm.trans h2.2)
    · intro i
      obtain ⟨r,hr,hr',hb⟩ := hc i
      exact lt_of_le_of_lt (diam_le_of_forall_dist_le hr hb) hr'
theorem finiteCover (d : ℕ) : {n : ℕ | HasDiamOnePartition d n}.Nonempty := by
  classical
  have hcover : closedBall (0 : E d) 1 ⊆ ⋃ y : E d, ball y (1/3) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩
  obtain ⟨t,ht⟩ := (isCompact_closedBall (0 : E d) 1).elim_finite_subcover
    (fun y => ball y (1/3)) (fun _ => isOpen_ball) hcover
  have index : ∀ z ∈ closedBall (0 : E d) 1, ∃ y : ↥t, dist z (y : E d) < (1:ℝ)/3 := by
    intro z hz
    obtain ⟨y,hy,hzy⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact ⟨⟨y,hy⟩,mem_ball.mp hzy⟩
  let e := Fintype.equivFin ↥t
  refine ⟨Fintype.card ↥t,?_⟩
  intro S hS
  obtain ⟨a,ha⟩ := unitHas hS
  have centered : ∀ x ∈ S, x - a ∈ closedBall (0 : E d) 1 := by
    intro x hx
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hS.1 x hx a ha
  have choice : ∀ x : E d, ∃ y : ↥t, x ∈ S → dist (x - a) (y : E d) < (1:ℝ)/3 := by
    intro x
    by_cases hx : x ∈ S
    · exact (index _ (centered x hx)).imp fun _ hi _ => hi
    · obtain ⟨y,_⟩ := index _ (centered a ha)
      exact ⟨y,fun hx' => (hx hx').elim⟩
  choose c hc using choice
  refine ⟨fun x => e (c x),fun i => ⟨2/3,by norm_num,by norm_num,?_⟩⟩
  intro x hx y hy
  have hxy : c x = c y := e.injective (hx.2.trans hy.2.symm)
  have h1 := hc x hx.1
  have h2 := hc y hy.1
  rw [hxy] at h1
  have h3 := dist_triangle_right (x-a) (y-a) (c y : E d)
  rw [dist_sub_right] at h3
  linarith

theorem solution : Audit.A2546.claim_3 ↔ Audit.A2546s3.claim_1 := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun d hd => h d hd (f d) ((samePartition d _).mpr (Nat.sInf_mem (finiteCover d)))⟩
  · rintro ⟨N,h⟩
    refine ⟨N,fun d hd q hq => le_trans (h d hd) ?_⟩
    have hmin : f d ≤ q := Nat.sInf_le (s := {n : ℕ | HasDiamOnePartition d n}) ((samePartition d q).mp hq)
    exact_mod_cast hmin

end Sub.S9878
