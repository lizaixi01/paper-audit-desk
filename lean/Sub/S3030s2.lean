import Mathlib
import Audit.A3030
import Audit.A3030s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3030s2

theorem solution : Audit.A3030.claim_2 ↔ Audit.A3030s2.claim_1 := by
  have hset : ∀ m : ℕ, Finset.Icc 1 m = (Finset.range m).image (fun i : ℕ => i + 1) := by
    intro m
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨x - 1, by omega, by omega⟩
    · intro h
      obtain ⟨y, hy, hyx⟩ := h
      omega
  have hinj : ∀ (s : Finset ℕ) (f : ℕ → ℕ), f = (fun i : ℕ => i + 1) →
      ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := by
    intro s f hf x _ y _ hxy
    rw [hf] at hxy
    exact Nat.add_right_cancel hxy
  have hH : ∀ m : ℕ, Audit.A3030.harmonicValue m =
      Finset.sum (Finset.Icc 1 m) (fun i : ℕ => (1 : ℚ) / (i : ℚ)) := by
    intro m
    simp only [Audit.A3030.harmonicValue]
    rw [hset m, Finset.sum_image (hinj (Finset.range m) (fun i : ℕ => i + 1) rfl)]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (((i + 1 : ℕ) : ℚ)) = (i : ℚ) + 1 := by
      push_cast
      ring
    rw [hi]
  have hEq : ∀ n : ℕ, Audit.A3030.beukersSum n = Audit.A3030s2.sum_expr n := by
    intro n
    simp only [Audit.A3030.beukersSum, Audit.A3030.binomialWeight, Audit.A3030s2.sum_expr]
    rw [hset n, Finset.sum_image (hinj (Finset.range n) (fun i : ℕ => i + 1) rfl)]
    apply Finset.sum_congr rfl
    intro k _
    rw [hH (n + (k + 1)), hH (n - (k + 1)), hH (k + 1)]
    push_cast
    ring
  unfold Audit.A3030.claim_2 Audit.A3030s2.claim_1
  rw [hEq 1, hEq 2, hEq 3]

end Sub.S3030s2
