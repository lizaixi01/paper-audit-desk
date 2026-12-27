import Mathlib
import Audit.A3330
import Audit.A3330s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s6

open Audit.A3330 Audit.A3330s6 Filter
open scoped Classical

theorem sameIndependentSets (n : ℕ) (E : Finset (Finset (Fin n))) :
    indepFam n E = claimIndepSets n E := by
  apply Finset.ext
  intro Z
  unfold indepFam claimIndepSets
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    intro e he hsub
    obtain ⟨x,hx,hz⟩ := h e he
    exact hz (hsub hx)
  · rintro ⟨_, h⟩
    refine ⟨Finset.subset_univ _, ?_⟩
    intro e he
    exact Finset.not_subset.mp (h e he)

theorem sameLhs (n r : ℕ) (E : Finset (Finset (Fin n))) (b : ℝ) :
    avgH E b r + Real.exp b * avgCard E = claimLhs n r E b := by
  have hv : ∀ Z : Finset (Fin n), hFun E Z b r = claimH n r E Z b := by
    intro Z
    have hset : Z.powersetCard r = Z.powerset.filter (fun e => e.card = r) := by
      ext e
      simp [Finset.mem_powersetCard]
    simp only [hFun, claimH, claimOmega, claimRSets, omegaCount, hset]
  simp only [avgH, avgCard, sameIndependentSets, hv, claimLhs, claimExpectation]

theorem sameRhs (n r : ℕ) (b : ℝ) :
    b * n / (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) = claimRhs n r b := by
  simp only [claimRhs, neg_mul]

theorem triangleBridge (n : ℕ) (E : Finset (Finset (Fin n))) :
    (∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E,
      ¬ ((e ∩ f).card = 1 ∧ (f ∩ g).card = 1 ∧ (g ∩ e).card = 1 ∧
        e ∩ f ≠ f ∩ g ∧ f ∩ g ≠ g ∩ e ∧ g ∩ e ≠ e ∩ f)) ↔
      ¬ claimHasTriangle n E := by
  constructor
  · rintro h ⟨e,he,f,hf,g,hg,_,_,_,ht⟩
    exact h e he f hf g hg ht
  · rintro h e he f hf g hg ht
    apply h
    refine ⟨e, he, f, hf, g, hg, ?_, ?_, ?_, ht⟩
    · rintro rfl
      exact ht.2.2.2.2.1 (Finset.inter_comm _ _)
    · rintro rfl
      exact ht.2.2.2.2.2 (Finset.inter_comm _ _)
    · rintro rfl
      exact ht.2.2.2.1 (Finset.inter_comm _ _)

theorem solution : Audit.A3330.claim_6 ↔ Audit.A3330s6.claim_1 := by
  constructor
  · intro h r n E hr hs hl ht ε hε
    have hp : 0 < 1 + ε := by linarith
    have hh := h r n hr E hs hl ((triangleBridge n E).mpr ht)
      (ε / (1 + ε)) (by positivity) ((div_lt_one hp).mpr (by linarith))
    obtain ⟨B,hB⟩ := eventually_atTop.1 hh
    refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro b hb
    have h' := hB b (le_trans (le_max_right _ _) hb)
    rw [sameLhs, sameRhs, show 1 - ε / (1 + ε) = (1 + ε)⁻¹ by field_simp; ring] at h'
    exact (inv_mul_le_iff₀ hp).mp h'
  · intro h r n hr E hs hl ht ε hε hlt
    have hp : 0 < 1 - ε := sub_pos.mpr hlt
    obtain ⟨B,_,hb⟩ := h r n E hr hs hl ((triangleBridge n E).mp ht)
      (ε / (1 - ε)) (div_pos hε hp)
    refine eventually_atTop.2 ⟨B, ?_⟩
    intro b hB
    have h' := hb b hB
    rw [show 1 + ε / (1 - ε) = (1 - ε)⁻¹ by field_simp; ring] at h'
    rw [sameLhs, sameRhs]
    exact (le_inv_mul_iff₀ hp).mp h'

end Sub.S3330s6
