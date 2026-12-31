import Mathlib
import Audit.A10246
import Audit.A10246s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s52

theorem solution : Audit.A10246.claim_52 ↔ Audit.A10246s52.claim_1 := by
  constructor
  · intro hA
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s d
      rfl
    · intro s xlim
      rfl
    · intro s xlim
      by_cases hx : xlim = (3 : ℝ) ∨ xlim = (2.5 : ℝ)
      · rcases hx with h | h
        · rw [h]
          dsimp [Audit.A10246s52.circleSafeStrip, Audit.A10246s52.circleCost]
          have hc := (hA 10 3 (by simp)).2.2
          exact abs_le.trans (hc s.x).symm
        · rw [h]
          dsimp [Audit.A10246s52.circleSafeStrip, Audit.A10246s52.circleCost]
          have hc := (hA 15 (2.5 : ℝ) (by simp)).2.2
          exact abs_le.trans (hc s.x).symm
      · dsimp [Audit.A10246s52.circleSafeStrip, Audit.A10246s52.circleCost]
        by_cases hgt : |s.x| > xlim
        · constructor
          · intro hle
            rw [if_pos hgt]
            linarith
          · intro hzero
            rw [if_pos hgt] at hzero
            linarith
        · have hle : |s.x| ≤ xlim := le_of_not_gt hgt
          have hzero : (if |s.x| > xlim then (1 : ℝ) else 0) = 0 := if_neg hgt
          exact ⟨fun _ => hzero, fun _ => hle⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · intro hB
    have hsafe := hB.2.2.1
    have hcond : ∀ (b x : ℝ),
        (if b < |x| then (1 : ℝ) else 0) = 0 ↔ -b ≤ x ∧ x ≤ b := by
      intro b x
      have hs := hsafe ⟨x, 0, 0, 0⟩ b
      dsimp [Audit.A10246s52.circleSafeStrip, Audit.A10246s52.circleCost] at hs
      exact hs.symm.trans abs_le
    intro r b hmem
    rw [List.mem_cons] at hmem
    rcases hmem with h | hmem
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨hr, hb⟩
      rw [hr, hb]
      exact ⟨by norm_num, by norm_num, hcond 2.5⟩
    · rw [List.mem_cons] at hmem
      rcases hmem with h | hmem
      · simp only [Prod.mk.injEq] at h
        rcases h with ⟨hr, hb⟩
        rw [hr, hb]
        exact ⟨by norm_num, by norm_num, hcond 3⟩
      · rw [List.mem_cons] at hmem
        rcases hmem with h | hmem
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨hr, hb⟩
          rw [hr, hb]
          exact ⟨by norm_num, by norm_num, hcond 2.5⟩
        · simp at hmem

end Sub.S10246s52
