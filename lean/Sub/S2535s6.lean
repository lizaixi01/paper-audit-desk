import Mathlib
import Audit.A2535
import Audit.A2535s6

set_option autoImplicit false

namespace Sub.S2535s6

theorem solution : Audit.A2535.claim_6 ↔ Audit.A2535s6.claim_1 := by
  have hClaim1 : Audit.A2535s6.claim_1 := by
    intro n
    have h1st : ∀ x : ℕ → Bool, ∀ i : ℕ, 1 ≤ i → i ≤ n →
        (x i = true ↔ i ∈ Audit.A2535s6.PositivePart n x) ∧
        (x i = false ↔ i ∈ Audit.A2535s6.NegativePart n x) := by
      intro x i hi1 hin
      constructor
      · simp only [Audit.A2535s6.PositivePart, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨hi1, hin, h⟩, fun h => h.2.2⟩
      · simp only [Audit.A2535s6.NegativePart, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨hi1, hin, h⟩, fun h => h.2.2⟩
    have h2nd : ∀ x : ℕ → Bool, Audit.A2535s6.Fn n x ↔
        ∀ a b c : ℕ, Audit.A2535s6.Pythagorean a b c → a ≤ n → b ≤ n → c ≤ n →
        ¬ (a ∈ Audit.A2535s6.PositivePart n x ∧ b ∈ Audit.A2535s6.PositivePart n x ∧ c ∈ Audit.A2535s6.PositivePart n x) ∧
        ¬ (a ∈ Audit.A2535s6.NegativePart n x ∧ b ∈ Audit.A2535s6.NegativePart n x ∧ c ∈ Audit.A2535s6.NegativePart n x) := by
      intro x
      constructor
      · intro h a b c hpy ha hb hc
        have hcl := h a b c hpy ha hb hc
        obtain ⟨ha1, hb1, hc1, hpeq⟩ := hpy
        cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c <;>
          simp_all [Audit.A2535s6.FnClause, Audit.A2535s6.PositivePart, Audit.A2535s6.NegativePart]
      · intro h a b c hpy ha hb hc
        have hconj := h a b c hpy ha hb hc
        obtain ⟨ha1, hb1, hc1, hpeq⟩ := hpy
        cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c <;>
          simp_all [Audit.A2535s6.FnClause, Audit.A2535s6.PositivePart, Audit.A2535s6.NegativePart]
    refine ⟨h1st, h2nd, ?_⟩
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Audit.A2535s6.PositivePart n x, Audit.A2535s6.NegativePart n x, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi2 : 1 ≤ i ∧ i ≤ n ∧ x i = true := hi
        exact ⟨hi2.1, hi2.2.1⟩
      · intro i hi
        have hi2 : 1 ≤ i ∧ i ≤ n ∧ x i = false := hi
        exact ⟨hi2.1, hi2.2.1⟩
      · intro i hi1 hin
        cases hxi : x i
        · right
          refine ⟨?_, ?_⟩
          · show 1 ≤ i ∧ i ≤ n ∧ x i = false
            exact ⟨hi1, hin, hxi⟩
          · intro hP
            have hP2 : 1 ≤ i ∧ i ≤ n ∧ x i = true := hP
            simp [hxi] at hP2
        · left
          refine ⟨?_, ?_⟩
          · show 1 ≤ i ∧ i ≤ n ∧ x i = true
            exact ⟨hi1, hin, hxi⟩
          · intro hN
            have hN2 : 1 ≤ i ∧ i ≤ n ∧ x i = false := hN
            simp [hxi] at hN2
      · intro a b c hpy ha hb hc
        exact (h2nd x).mp hx a b c hpy ha hb hc
    · rintro ⟨P, Q, hPb, hQb, hPart, hTrip⟩
      classical
      refine ⟨fun i => if i ∈ P then true else false, ?_⟩
      intro a b c hpy ha hb hc
      have haPart := hPart a hpy.1 ha
      have hbPart := hPart b hpy.2.1 hb
      have hcPart := hPart c hpy.2.2.1 hc
      obtain ⟨hNotP, hNotQ⟩ := hTrip a b c hpy ha hb hc
      simp only [Audit.A2535s6.FnClause]
      rcases haPart with ⟨haP, haQ⟩ | ⟨haQ, haP⟩ <;>
        rcases hbPart with ⟨hbP, hbQ⟩ | ⟨hbQ, hbP⟩ <;>
        rcases hcPart with ⟨hcP, hcQ⟩ | ⟨hcQ, hcP⟩ <;>
        simp_all
  constructor
  · intro _
    exact hClaim1
  · intro _
    exact Audit.A2535.prove_claim_6

end Sub.S2535s6
