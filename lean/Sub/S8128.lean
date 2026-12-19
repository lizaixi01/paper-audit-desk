import Mathlib
import Audit.A7285

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8128

open Audit.A7285 Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem separate {V : Type} [DecidableEq V] {A B : Finset V}
    {x : ℝ} (one : 1 ≤ x) (a : 3*x ≤ A.card) (b : 2*x ≤ B.card) :
    ∃ C ⊆ A, ∃ D ⊆ B, Disjoint C D ∧ x ≤ C.card ∧
      x ≤ D.card ∧ (B.card:ℝ) ≤ 2*D.card := by
  let I := A∩B
  obtain ⟨L,sub,num⟩ := exists_subset_card_eq (Nat.div_le_self I.card 2)
  let C := A \ (I \ L)
  let D := B \ L
  have ia : I ⊆ A := inter_subset_left
  have ib : I ⊆ B := inter_subset_right
  have dis : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro u uc ud
    obtain ⟨ua,no⟩ := mem_sdiff.mp uc
    obtain ⟨ub,un⟩ := mem_sdiff.mp ud
    exact no (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ua,ub⟩,un⟩)
  have hI := card_sdiff_add_card_eq_card sub
  have hC : C.card+(I \ L).card=A.card := card_sdiff_add_card_eq_card (sdiff_subset.trans ia)
  have hD : D.card+L.card=B.card := card_sdiff_add_card_eq_card (sub.trans ib)
  have leA := card_le_card ia
  have leB := card_le_card ib
  have lc : (A.card:ℝ) ≤ 2*C.card+1 := by exact_mod_cast (by omega : A.card ≤ 2*C.card+1)
  have ld : (B.card:ℝ) ≤ 2*D.card := by exact_mod_cast (by omega : B.card ≤ 2*D.card)
  exact ⟨C,sdiff_subset,D,sdiff_subset,dis,by linarith,by linarith,ld⟩

theorem edgeSum (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (G.interedges A B).card = ∑ x∈A, (G.neighborFinset x ∩ B).card := by
  rw [interedges_def,card_filter,sum_product]
  apply sum_congr rfl
  intro x _
  rw [←card_filter]
  congr 1
  ext y
  simp [mem_neighborFinset,and_comm]

theorem prove_claim_5 : Audit.A7285.claim_5 := by
  intro n G ε ρ B hn dense eps large
  let A := univ.filter (fun x => ((G.neighborFinset x ∩ B).card:ℝ) < ρ/2*B.card)
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have one := (div_le_iff₀ pn).mp eps
  by_contra! h
  have bound : 3*(ε*n) ≤ A.card := by rwa [←mul_assoc]
  obtain ⟨C,subC,D,subD,dis,c,d,half⟩ := separate one bound (by rwa [←mul_assoc] :
    2*(ε*n) ≤ B.card)
  have pc : 0 < (C.card:ℝ) := by linarith
  have pd : 0 < (D.card:ℝ) := by linarith
  have nc := card_pos.mp (Nat.cast_pos.mp pc)
  have nd := card_pos.mp (Nat.cast_pos.mp pd)
  have bg := dense C D (subset_univ _) (subset_univ _) dis nc nd
    (by simpa using c) (by simpa using d)
  rw [edgeDensity_def] at bg
  push_cast at bg
  rw [le_div_iff₀ (mul_pos pc pd),edgeSum,Nat.cast_sum] at bg
  have low (x) (hx : x∈C) : ((G.neighborFinset x ∩ D).card:ℝ) < ρ*D.card := by
    have lt := (mem_filter.mp (subC hx)).2
    have rp : 0 < ρ := by
      by_contra! hz
      linarith [mul_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg B.card),
        show 0 ≤ ((G.neighborFinset x ∩ B).card:ℝ) by positivity]
    have le := Nat.cast_le (α:=ℝ) |>.mpr
      (card_le_card (inter_subset_inter (Subset.refl (G.neighborFinset x)) subD))
    linarith [mul_le_mul_of_nonneg_left half rp.le]
  have bad := sum_lt_sum_of_nonempty nc low
  rw [sum_const,nsmul_eq_mul] at bad
  linarith

end Sub.S8128
