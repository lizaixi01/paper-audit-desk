import Audit.A11129
import Audit.A11129s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11193

open Finset
open Audit.A11129 Audit.A11129s1

theorem agreeDensity {n : ℕ} (T : HoleEdges n) (A B : Finset (Fin n)) :
    holeDensity T A B = klrDensity T A B := by
  have h : T ∩ (A ×ˢ B) = T.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B) := by
    ext e
    simp
  simp only [holeDensity, klrDensity, h, Nat.cast_mul]

theorem agreeFamily {n : ℕ} (T S : HoleEdges n) (m : ℕ) (ε : ℝ) :
    holeFamily T S m ε = klrExtensions T S m ε := by
  classical
  ext G
  simp only [holeFamily, klrExtensions, mem_filter, mem_powersetCard]
  by_cases hg : G.card = m
  · simp only [holeRegular, klrRegular, agreeDensity, hg, Nat.cast_pow]
  · simp [hg]

theorem noExtensions {n : ℕ} (T S : HoleEdges n) (m : ℕ) (ε : ℝ)
    (hs : ¬ S.card ≤ m) : klrExtensions T S m ε = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro G h
  simp only [klrExtensions, mem_filter, mem_powersetCard] at h
  exact hs ((card_le_card h.2.1).trans h.1.2.le)

theorem solution : Audit.A11129.claim_1 ↔ Audit.A11129s1.claim_1 := by
  constructor
  · intro H α₀ β ha hb
    obtain ⟨ε, hp, bound⟩ := H α₀ β ha hb
    refine ⟨ε, hp, ?_⟩
    rintro n _ T ⟨α, hlo, hhi, A, B, hA, hB, hd⟩ S hs m hm hn
    by_cases ht : S.card ≤ m
    · rw [klrBinomial, ite_eq_left ht, ← agreeFamily]
      exact bound n T A B α hlo hhi hA hB (by rw [agreeDensity]; exact hd) S hs m hm hn
    · rw [noExtensions T S m ε ht, klrBinomial, ite_eq_right ht]
      simp
  · intro H α₀ β ha hb
    obtain ⟨ε, hp, bound⟩ := H α₀ β ha hb
    refine ⟨ε, hp, ?_⟩
    intro n T A B α hlo hhi hA hB hd S hs m hm hn
    by_cases nz : n = 0
    · have hm0 : m = 0 := Nat.eq_zero_of_le_zero (by simpa [nz] using hn)
      have hc : (holeFamily T S m ε).card ≤ (T.powersetCard m).card :=
        by
          apply card_le_card
          intro G hG
          simp only [holeFamily, mem_filter] at hG
          exact hG.1
      rw [card_powersetCard, hm0, Nat.choose_zero_right] at hc
      simpa [hm0] using (show ((holeFamily T S 0 ε).card : ℝ) ≤ 1 by exact_mod_cast hc)
    have hole : klrHasHole T α₀ β :=
      ⟨α, hlo, hhi, A, B, hA, hB, by rw [← agreeDensity]; exact hd⟩
    rw [agreeFamily]
    by_cases ht : S.card ≤ m
    · simpa only [klrBinomial, ite_eq_left ht] using
        bound n (Nat.pos_of_ne_zero nz) T hole S hs m hm hn
    · rw [noExtensions T S m ε ht, card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg hb.le _) (Nat.cast_nonneg _)

end Sub.S11193
