import Mathlib
import Audit.A3538
import Audit.A3538s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s6

universe u

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3538.claim_6.{u} ↔ Audit.A3538s6.claim_1 := by
  unfold Audit.A3538.claim_6 Audit.A3538s6.claim_1
  constructor
  · intro h k x hx
    let e : ℕ ↪ ULift.{u} ℕ := ⟨ULift.up,fun _ _ h => congrArg ULift.down h⟩
    have hh := h (ULift.{u} ℕ) ((Finset.range k).map e) (fun i => x i.down) (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact hx j (Finset.mem_range.mp hj))
    rw [Finset.sum_map, Finset.prod_map] at hh
    change (∑ i ∈ Finset.range k, x i) ≤ ∏ i ∈ Finset.range k, x i at hh
    exact hh
  · intro h ι s x hx
    classical
    let e : Fin s.card ≃ s := (s.equivFinOfCardEq rfl).symm
    let y : ℕ → ℝ := fun i => if hi : i < s.card then x (e ⟨i,hi⟩) else 2
    have hy : ∀ i, i < s.card → 2 ≤ y i := by
      intro i hi
      dsimp only [y]
      rw [dif_pos hi]
      exact hx _ (e ⟨i,hi⟩).2
    have hsum : ∑ i ∈ Finset.range s.card, y i = ∑ i ∈ s, x i := by
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        _ = ∑ i : Fin s.card, x (e i) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [y]
          rw [dif_pos i.isLt]
        _ = ∑ i : s, x i := e.sum_comp (fun i : s => x i)
        _ = _ := Finset.sum_coe_sort s x
    have hprod : ∏ i ∈ Finset.range s.card, y i = ∏ i ∈ s, x i := by
      rw [← Fin.prod_univ_eq_prod_range]
      calc
        _ = ∏ i : Fin s.card, x (e i) := by
          apply Finset.prod_congr rfl
          intro i _
          dsimp only [y]
          rw [dif_pos i.isLt]
        _ = ∏ i : s, x i := e.prod_comp (fun i : s => x i)
        _ = _ := Finset.prod_coe_sort s x
    simpa only [hsum,hprod] using h s.card y hy

end Sub.S3538s6
