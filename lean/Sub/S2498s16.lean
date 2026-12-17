import Mathlib
import Audit.A2498
import Audit.A2498s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2498s16

theorem solution : Audit.A2498.claim_16 ↔ Audit.A2498s16.claim_1 := by
  have h_ne : ∀ x : Fin 7 → ZMod 3,
      (1 ≤ (Finset.univ.filter (fun i : Fin 7 => x i ≠ 0)).card) ↔ x ≠ 0 := by
    intro x
    constructor
    · intro h h0
      rw [h0] at h
      simp at h
    · intro h
      obtain ⟨i, hi⟩ := not_forall.mp (fun h0 => h (funext h0))
      exact Nat.succ_le_of_lt
        (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have hg : Audit.A2498.gFun 7 2 = Audit.A2498s16.gFun 7 2 := by
    funext x
    unfold Audit.A2498.gFun Audit.A2498s16.gFun Audit.A2498s16.hamWt
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, (h_ne x).mpr hx]
  have hc : ∀ c : {x : Fin 7 → ZMod 3 // x ≠ 0} → ZMod 3,
      c ∈ Audit.A2498.ternaryCode (Audit.A2498.gFun 7 2) ↔
      c ∈ Audit.A2498s16.codeOf 7 (Audit.A2498s16.gFun 7 2) := by
    intro c
    rw [hg]
    unfold Audit.A2498.ternaryCode Audit.A2498.ternaryCodeMap Audit.A2498s16.codeOf
    simp only [LinearMap.mem_range, Prod.exists]
    constructor
    · rintro ⟨u, v, rfl⟩
      exact ⟨u, v, fun x => rfl⟩
    · rintro ⟨u, v, h⟩
      exact ⟨u, v, funext (fun x => (h x).symm)⟩
  have hwt : ∀ c : {x : Fin 7 → ZMod 3 // x ≠ 0} → ZMod 3,
      Audit.A2498.subWt c = Audit.A2498s16.codeWt c := by
    intro c
    unfold Audit.A2498.subWt Audit.A2498s16.codeWt
    congr!
  have hwt_ne : ∀ c : {x : Fin 7 → ZMod 3 // x ≠ 0} → ZMod 3,
      Audit.A2498.subWt c ≠ 0 ↔ c ≠ 0 := by
    intro c
    unfold Audit.A2498.subWt
    rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
    constructor
    · rintro ⟨i, hi⟩ h0
      rw [Finset.mem_filter] at hi
      exact hi.2 (congrFun h0 i)
    · intro h
      obtain ⟨i, hi⟩ := not_forall.mp (fun h0 => h (funext h0))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  unfold Audit.A2498.claim_16 Audit.A2498s16.claim_1 Audit.A2498s16.fiveWeight
  rw [← Set.ncard_coe_finset]
  refine iff_of_eq (congrArg (fun S : Set ℕ => S.ncard = 5) ?_)
  ext w
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨c, rfl⟩, hw⟩
    exact ⟨c.1, ⟨(hc c.1).mp c.2, (hwt_ne c.1).mp hw⟩, (hwt c.1).symm⟩
  · rintro ⟨c, ⟨hc_mem, hc_ne⟩, rfl⟩
    refine ⟨⟨⟨c, (hc c).mpr hc_mem⟩, hwt c⟩, ?_⟩
    rw [← hwt c]
    exact (hwt_ne c).mpr hc_ne

end Sub.S2498s16
