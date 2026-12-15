import Mathlib
import Audit.A3030
import Audit.A3030s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3030s1

theorem solution : Audit.A3030.claim_1 ↔ Audit.A3030s1.claim_1 := by
  have hreindex : ∀ (g : ℕ → ℚ) (n : ℕ),
      (∑ k ∈ Finset.Icc 1 n, g k) = ∑ k ∈ Finset.range n, g (k + 1) := by
    intro g n
    have hset : Finset.Icc 1 n = (Finset.range n).image (fun k : ℕ => k + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        exact ⟨x - 1, by omega, by omega⟩
      · intro hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨by omega, by omega⟩
    have hinj : ∀ a ∈ Finset.range n, ∀ b ∈ Finset.range n,
        (fun k : ℕ => k + 1) a = (fun k : ℕ => k + 1) b → a = b := by
      intro a _ b _ hab
      simp only [] at hab
      omega
    rw [hset, Finset.sum_image hinj]
  have hharm : ∀ m : ℕ, Audit.A3030.harmonicValue m =
      ∑ i ∈ Finset.Icc 1 m, (1 : ℚ) / (i : ℚ) := by
    intro m
    unfold Audit.A3030.harmonicValue
    rw [hreindex (fun i : ℕ => (1 : ℚ) / (i : ℚ)) m]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Nat.cast_add, Nat.cast_one]
  have heq : ∀ n : ℕ, Audit.A3030.beukersSum n =
      Finset.sum (Finset.Icc 1 n) (fun k : ℕ =>
        ((k : ℚ) * (Nat.choose n k : ℚ) ^ 2 * (Nat.choose (n + k) k : ℚ) ^ 2) *
        ((1 : ℚ) / (2 * (k : ℚ)) +
         Finset.sum (Finset.Icc 1 (n + k)) (fun i : ℕ => (1 : ℚ) / (i : ℚ)) +
         Finset.sum (Finset.Icc 1 (n - k)) (fun i : ℕ => (1 : ℚ) / (i : ℚ)) -
         2 * Finset.sum (Finset.Icc 1 k) (fun i : ℕ => (1 : ℚ) / (i : ℚ)))) := by
    intro n
    unfold Audit.A3030.beukersSum
    rw [hreindex]
    apply Finset.sum_congr rfl
    intro k _
    unfold Audit.A3030.binomialWeight
    rw [hharm (n + (k + 1)), hharm (n - (k + 1)), hharm (k + 1)]
    push_cast
    ring
  unfold Audit.A3030.claim_1 Audit.A3030s1.claim_1
  constructor
  · intro h n hn
    rw [← heq n]
    exact h n hn
  · intro h n hn
    rw [heq n]
    exact h n hn

end Sub.S3030s1
