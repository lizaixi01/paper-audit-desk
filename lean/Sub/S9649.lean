import Mathlib
import Audit.A7273

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9649

theorem prove_claim_15 : Audit.A7273.claim_15 := by
  intro N d o l hexp A
  classical
  obtain ⟨-, hsamples⟩ := hexp
  have hterm : ∀ G ∈ (Audit.A7273.graphs N d).toFinset,
      Audit.A7273.chance (Audit.A7273.samples G o l)
          (fun s => (⟨G, o, l, s⟩ : Audit.A7273.Swap N).G ∈ A) =
        if G ∈ A then 1 else 0 := by
    intro G hG
    have hGmem : G ∈ Audit.A7273.graphs N d := Set.mem_toFinset.mp hG
    unfold Audit.A7273.chance
    by_cases hGA : G ∈ A
    · rw [if_pos hGA]
      have hset : {s ∈ Audit.A7273.samples G o l |
          (⟨G, o, l, s⟩ : Audit.A7273.Swap N).G ∈ A} =
          Audit.A7273.samples G o l := by
        ext s
        simp [hGA]
      rw [hset]
      have hne : (Audit.A7273.samples G o l).ncard ≠ 0 := by
        intro hzero
        have hempty := (Set.ncard_eq_zero).mp hzero
        exact (Set.nonempty_iff_ne_empty.mp (hsamples G hGmem)) hempty
      exact div_self (by exact_mod_cast hne)
    · rw [if_neg hGA]
      have hset : {s ∈ Audit.A7273.samples G o l |
          (⟨G, o, l, s⟩ : Audit.A7273.Swap N).G ∈ A} = ∅ := by
        ext s
        simp [hGA]
      rw [hset]
      simp
  unfold Audit.A7273.chance Audit.A7273.joint
  congr 1
  rw [Finset.sum_congr rfl hterm]
  have hset : {G ∈ Audit.A7273.graphs N d | G ∈ A} =
      ↑((Audit.A7273.graphs N d).toFinset.filter (fun G => G ∈ A)) := by
    ext G
    simp [Set.mem_toFinset]
  rw [hset, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Set.ncard_eq_toFinset_card']
  simp

end Sub.S9649
