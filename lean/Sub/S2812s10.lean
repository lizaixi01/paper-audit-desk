import Audit.A2812
import Audit.A2812s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2812s10

open Finset

theorem coordinate_count (a b n : ℕ) :
    Audit.A2812.denum ![a,b] n = Audit.A2812s10.representations a b n := by
  unfold Audit.A2812.denum Audit.A2812.denumSet Audit.A2812s10.representations
  refine Finset.card_bij (fun x _ => (x 0,x 1)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,hEq⟩ := Finset.mem_filter.mp hx
    have h := Fintype.mem_piFinset.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h 0,h 1⟩,?_⟩
    rw [Fin.sum_univ_two] at hEq
    exact hEq
  · intro x _ y _ he
    funext i
    refine Fin.cases (congrArg Prod.fst he) ?_ i
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj]
    exact congrArg Prod.snd he
  · intro z hz
    obtain ⟨hz,hEq⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
    refine ⟨![z.1,z.2],Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩,rfl⟩
    · intro i
      refine Fin.cases ha ?_ i
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      exact hb
    · rw [Fin.sum_univ_two]
      exact hEq

theorem weighted_eq (a b p : ℕ) (z : ℂ) :
    Audit.A2812.sWeightedSum ![a,b] p 1 z = Audit.A2812s10.weighted a b p z := by
  unfold Audit.A2812.sWeightedSum Audit.A2812s10.weighted
  apply tsum_congr
  intro n
  rw [coordinate_count,pow_one]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2812.claim_10 ↔ Audit.A2812s10.claim_1 := by
  unfold Audit.A2812.claim_10 Audit.A2812s10.claim_1
  constructor
  · rintro ⟨hg,he⟩
    refine ⟨?_,?_⟩
    · intro z hz
      have h := he z hz
      rw [weighted_eq 7 5 0 z,weighted_eq 7 5 1 z,weighted_eq 7 5 2 z,
        weighted_eq 7 5 3 z,weighted_eq 7 5 4 z,weighted_eq 7 5 5 z] at h
      exact h
    · intro a b p hab z hz hn
      rw [← weighted_eq]
      exact hg p a b hab.1 hab.2.1 hab.2.2 z hn hz
  · rintro ⟨he,hg⟩
    refine ⟨?_,?_⟩
    · intro p a b ha hb hc z hn hz
      rw [weighted_eq]
      exact hg a b p ⟨ha,hb,hc⟩ z hz hn
    · intro z hz
      rw [weighted_eq 7 5 0 z,weighted_eq 7 5 1 z,weighted_eq 7 5 2 z,
        weighted_eq 7 5 3 z,weighted_eq 7 5 4 z,weighted_eq 7 5 5 z]
      exact he z hz

end Sub.S2812s10
