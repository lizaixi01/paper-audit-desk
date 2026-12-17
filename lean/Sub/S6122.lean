import Audit.A4033
import Audit.A4033s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6122

open Finset Audit.A4033

theorem solution : Audit.A4033.claim_12 ↔ Audit.A4033s12.claim_1 := by
  let κ := fun (r : ℕ) (A : Finset ℕ) =>
    ((Icc 0 r).filter fun k => (A ∩ Icc 1 (2 * k)).card = k).sup id
  let p := fun (r : ℕ) (A : Finset ℕ) =>
    let I := Icc 1 (2 * κ r A)
    if A = specialC r then specialC r
    else if 1 ∈ A then A else (A \ I) ∪ (I \ A)
  -- Compare the largest equality index with the largest threshold index.
  have hk (r : ℕ) (A : Finset ℕ) (ha : A.card = r) : κ r A = lastHalf A := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k h
      have he : countAt A (2 * k) = k := (mem_filter.mp h).2
      exact last_ge he.ge
    · have hm : lastHalf A ∈ (Icc 0 r).filter
          (fun k => (A ∩ Icc 1 (2 * k)).card = k) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (last_bound A).trans ha.le⟩, last_half A⟩
      exact Finset.le_sup (f := id) hm
  have hp (r : ℕ) (A : Finset ℕ) (ha : A.card = r) : p r A = hmMap r A := by
    by_cases hc : A = specialC r
    · subst A
      simp only [p, hmMap, ite_true]
    · simp only [p, hmMap, ite_eq_right hc, starMap, flipHalf, Finset.symmDiff_def,
        initialN, hk r A ha]
  have star (n r : ℕ) (A : Finset ℕ) (ha : A.card = r) :
      (p r A ⊆ Icc 1 n ∧ (p r A).card = r ∧ 1 ∈ p r A) ↔
      hmMap r A ∈ fullStar n r 1 := by
    simp only [hp r A ha, in_star, in_layer, initialN, and_assoc]
  constructor
  · intro h n r F hr hn hu hm hns hs
    change specialC r ∈ F → ∀ A ∈ F,
      p r A ⊆ Icc 1 n ∧ (p r A).card = r ∧ 1 ∈ p r A
    intro _hc A ha
    have hu' : uniformFam n r F := by
      intro B hb
      exact in_layer.mpr (hu B hb)
    have hm' : meetsFam F := by
      intro B hb D hd
      obtain ⟨x, hx⟩ := hm B hb D hd
      exact Finset.not_disjoint_iff.mpr ⟨x, mem_inter.mp hx⟩
    have hns' : ¬hasCenter n F := by
      rintro ⟨x, hx, hall⟩
      obtain ⟨B, hb, hxb⟩ := hns x hx
      exact hxb (hall B hb)
    have hs' : shiftedF n F := by
      intro i j hj hji hin
      have closed (B : Finset ℕ) (hb : B ∈ F) : moveS i j B ∈ F := by
        rw [move_formula]
        split
        · rename_i hmove
          exact hs B hb i j hj hji hin hmove.1 hmove.2
        · exact hb
      ext B
      rw [in_move]
      constructor
      · rintro (⟨hb, _⟩ | ⟨_, D, hd, rfl⟩)
        · exact hb
        · exact closed D hd
      · exact fun hb => Or.inl ⟨hb, closed B hb⟩
    exact (star n r A (hu A ha).2).mpr
      ((h n r hr hn F hu' hs' hm' hns').2 (mem_image_of_mem _ ha))
  · intro h n r hr hn F hu hs hm hns
    have hns' : ∀ x ∈ Icc 1 n, ∃ B ∈ F, x ∉ B := by
      intro x hx
      by_contra! hall
      exact hns ⟨x, hx, hall⟩
    have hC := no_center_C (by omega) hu hs hns
    refine ⟨hmMap_inj hn.le hu hs hm, ?_⟩
    intro B hb
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
    apply (star n r A (in_layer.mp (hu ha)).2).mp
    refine h n r F hr hn (fun _ hd => in_layer.mp (hu hd)) ?_ hns' ?_ hC A ha
    · intro D hd E he
      obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp (hm hd he)
      exact ⟨x, mem_inter.mpr ⟨hx, hx'⟩⟩
    · intro D hd i j hj hji hin hi hj'
      exact shifted_mem hs hd hj hji hin hi hj'

end Sub.S6122
