import Mathlib
import Audit.A2807
import Audit.A2807s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2807s1

set_option maxHeartbeats 100000 in
theorem lyndon_bridge (θ : ℕ) (u : List (Fin θ)) : Audit.A2807.isLyndon u ↔ u ∈ Audit.A2807s1.lyndonSet θ := by
  unfold Audit.A2807.isLyndon Audit.A2807s1.lyndonSet Audit.A2807s1.wordLT
  change (u ≠ [] ∧ _) ↔ (u ≠ [] ∧ _)
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn,fun v w hv hw he => (List.lt_iff_lex_lt u w).mp (h v w hv hw he.symm)⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn,fun v w hv hw he => (List.lt_iff_lex_lt u w).mpr (h v w hv hw he.symm)⟩

set_option maxHeartbeats 100000 in
theorem singleton_bridge (θ : ℕ) (u : List (Fin θ)) : u.length = 1 ↔ u ∈ Set.range (fun i : Fin θ => [i]) := by
  rw [List.length_eq_one_iff]
  exact ⟨fun ⟨i,h⟩ => ⟨i,h.symm⟩,fun ⟨i,h⟩ => ⟨i,h.symm⟩⟩

set_option maxHeartbeats 100000 in
theorem factor_bridge (θ : ℕ) (u : List (Fin θ)) :
    (∃ u₁ u₂ : List (Fin θ), Audit.A2807.isLyndon u₁ ∧ Audit.A2807.isLyndon u₂ ∧ u₁ < u₂ ∧ u = u₁ ++ u₂) ↔
      (∃ u₁ u₂ : List (Fin θ), u₁ ∈ Audit.A2807s1.lyndonSet θ ∧ u₂ ∈ Audit.A2807s1.lyndonSet θ ∧ Audit.A2807s1.wordLT θ u₁ u₂ ∧ u = u₁ ++ u₂) := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,hu⟩
    exact ⟨a,b,(lyndon_bridge θ a).mp ha,(lyndon_bridge θ b).mp hb,(List.lt_iff_lex_lt a b).mp hab,hu⟩
  · rintro ⟨a,b,ha,hb,hab,hu⟩
    exact ⟨a,b,(lyndon_bridge θ a).mpr ha,(lyndon_bridge θ b).mpr hb,(List.lt_iff_lex_lt a b).mpr hab,hu⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2807.claim_1 ↔ Audit.A2807s1.claim_1 := by
  unfold Audit.A2807.claim_1 Audit.A2807s1.claim_1
  constructor
  · intro h θ u hu
    exact (lyndon_bridge θ u).symm.trans ((h θ u (fun he => hu ((singleton_bridge θ u).mp he))).trans (factor_bridge θ u))
  · intro h θ u hu
    exact (lyndon_bridge θ u).trans ((h θ u (fun he => hu ((singleton_bridge θ u).mpr he))).trans (factor_bridge θ u).symm)

end Sub.S2807s1
