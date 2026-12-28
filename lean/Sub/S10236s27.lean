import Mathlib
import Audit.A10236
import Audit.A10236s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s27

open Audit.A10236 Audit.A10236s27 Finset Filter Asymptotics

private theorem regroup (p : ℕ) : twoThreeGroupChoices p = pairChoices p := by
  let U : Finset (Fin p) := Finset.univ
  let T := (Finset.univ : Finset (Finset (Fin p) × Finset (Fin p))).filter
    (fun ab => ab.1.card = 2 ∧ ab.2.card = 3 ∧ ab.1 ∩ ab.2 = ∅)
  have maps : Set.MapsTo (fun z : Finset (Fin p) × Finset (Fin p) => z.1) ↑T ↑(U.powersetCard 2) := by
    intro z hz
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hz).2.1⟩
  change T.card = ∑ a ∈ U.powersetCard 2, ((U \ a).powersetCard 3).card
  rw [card_eq_sum_card_fiberwise maps]
  refine Finset.sum_congr rfl fun a ha => ?_
  refine Finset.card_bij (fun pair _ => pair.2) ?_ ?_ ?_
  · intro pair hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨_,hc,hd⟩ := (mem_filter.mp hm).2
    refine mem_powersetCard.mpr ⟨?_,hc⟩
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rw [← he]
    exact fun hit => disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hd) hit hi
  · intro x hx y hy hxy
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy
  · intro b hb
    obtain ⟨hsub,hb⟩ := mem_powersetCard.mp hb
    have hd : Disjoint a b := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hsub h2)).2 h1
    refine ⟨(a,b),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩,rfl⟩
    exact ⟨(mem_powersetCard.mp ha).2,hb,disjoint_iff_inter_eq_empty.mp hd⟩

private theorem rate (f : ℕ → ℕ) :
    (∃ C N : ℕ, 0 < C ∧ ∀ p : ℕ, N ≤ p → f p ≤ C * p^5) ↔
    IsBigO atTop (fun p : ℕ => (f p : ℝ)) (fun p : ℕ => (p : ℝ)^5) := by
  rw [isBigO_iff']
  constructor
  · rintro ⟨C,N,hC,h⟩
    refine ⟨C,by exact_mod_cast hC,eventually_atTop.2 ⟨N,?_⟩⟩
    intro p hp
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg
      (pow_nonneg (Nat.cast_nonneg _) 5)]
    exact_mod_cast h p hp
  · rintro ⟨c,hc,h⟩
    obtain ⟨C,hC⟩ := exists_nat_gt c
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    refine ⟨C,N,by exact_mod_cast hc.trans hC,?_⟩
    intro p hp
    have h' := hN p hp
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg
      (pow_nonneg (Nat.cast_nonneg _) 5)] at h'
    have h'' := h'.trans (mul_le_mul_of_nonneg_right hC.le (pow_nonneg (Nat.cast_nonneg _) 5))
    exact_mod_cast h''

theorem solution : Audit.A10236.claim_27 ↔ Audit.A10236s27.claim_1 := by
  unfold Audit.A10236.claim_27 Audit.A10236s27.claim_1
  have h : twoThreeGroupChoices = pairChoices := funext regroup
  rw [h, rate]

end Sub.S10236s27
