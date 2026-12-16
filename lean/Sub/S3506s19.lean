import Mathlib
import Audit.A3506
import Audit.A3506s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s19

theorem solution : Audit.A3506.claim_19 ↔ Audit.A3506s19.claim_1 := by
  have hsum : ∀ (N : ℕ) (p : ℝ),
      (∑ t : Finset (Fin N), p ^ t.card * (1 - p) ^ (N - t.card)) =
        ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
    intro N p
    have hmaps : ∀ t ∈ (Finset.univ : Finset (Finset (Fin N))),
        t.card ∈ Finset.range (N + 1) := by
      intro t ht
      have hle : t.card ≤ N := by
        have h := Finset.card_le_univ t
        simp at h
        exact h
      simp
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro k hk
    have hset : Finset.univ.filter (fun t : Finset (Fin N) => t.card = k) =
        Finset.powersetCard k Finset.univ := by
      ext t
      simp [Finset.mem_powersetCard]
    have hcard : (Finset.univ.filter (fun t : Finset (Fin N) => t.card = k)).card =
        Nat.choose N k := by
      rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc (∑ t ∈ Finset.univ.filter (fun t : Finset (Fin N) => t.card = k),
            p ^ t.card * (1 - p) ^ (N - t.card)) =
          ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin N) => t.card = k),
            p ^ k * (1 - p) ^ (N - k) := by
          apply Finset.sum_congr rfl
          intro t ht
          simp at ht
          rw [ht]
      _ = (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          ring
  have hbin : ∀ (N : ℕ) (p : ℝ),
      (∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)) =
        (p + (1 - p)) ^ N := by
    intro N p
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  constructor
  · intro h N p hp0 hp1
    rw [← hsum N p]
    exact h N p
  · intro h N p
    rw [hsum N p]
    by_cases hp : 0 ≤ p ∧ p ≤ 1
    · exact h N p hp.1 hp.2
    · have h0 := h N 0 (by norm_num) (by norm_num)
      rw [hbin N p]
      rw [hbin N 0] at h0
      have he : p + (1 - p) = (0 : ℝ) + (1 - (0 : ℝ)) := by ring
      rw [he]
      exact h0

end Sub.S3506s19
