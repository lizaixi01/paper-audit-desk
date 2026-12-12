import Mathlib
import Audit.A2487
import Audit.A2487s1

set_option autoImplicit false

namespace Sub.S2487s1

theorem solution : Audit.A2487.claim_1 ↔ Audit.A2487s1.claim_1 := by
  have eFirst : ∀ m : ℕ, 1 ≤ m → Audit.A2487.firstSum m =
      (∑ k ∈ Finset.Icc 0 (m - 1),
        (-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) * ((m : ℝ) - (k : ℝ)) ^ (2 * m - 1)) +
      2 * (∑ k ∈ Finset.Icc 1 (m - 1),
        (-1 : ℝ) ^ k * (∑ ℓ ∈ Finset.Icc 0 (m - k - 1),
          (-1 : ℝ) ^ ℓ * (Nat.choose (2 * m) ℓ : ℝ) *
            ((m : ℝ) - (k : ℝ) - (ℓ : ℝ)) ^ (2 * m - 1))) := by
    intro m hm
    unfold Audit.A2487.firstSum
    have e1 : Finset.Icc 0 (m - 1) = Finset.range m := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    have e2 : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [e1, e2]
    refine congrArg₂ (fun x y : ℝ => x + y) rfl ?_
    refine congrArg (fun x : ℝ => 2 * x) ?_
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have e3 : Finset.Icc 0 (m - k - 1) = Finset.range (m - k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rw [e3]
  have eWeighted : ∀ m : ℕ, 1 ≤ m → Audit.A2487.weightedSum m =
      ∑ ℓ ∈ Finset.Icc 1 (2 * m),
        (-1 : ℝ) ^ ℓ * (1 / (2 : ℝ) ^ ℓ) *
          (1 / (ℓ : ℝ) - 1 / ((m : ℝ) + 1)) *
          (Nat.choose (2 * m + 1) ℓ : ℝ) *
          (∑ q ∈ Finset.Icc 0 ℓ,
            (Nat.choose ℓ q : ℝ) * (2 * (q : ℝ) - (ℓ : ℝ)) ^ (2 * m)) := by
    intro m hm
    unfold Audit.A2487.weightedSum
    have eSet : Finset.Icc 1 (2 * m) = Finset.Ico 1 (2 * m + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [eSet, Finset.sum_Ico_eq_sum_range]
    have hr : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hr]
    apply Finset.sum_congr rfl
    intro i hi
    have hshift : 1 + i = i + 1 := by omega
    rw [hshift]
    dsimp only
    have einner : Finset.Icc 0 (i + 1) = Finset.range (i + 1 + 1) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rw [einner]
    ring
  have eConv : ∀ m : ℕ, Audit.A2487.convolution Audit.A2487.tangentNumber m =
      ∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (2 * m) (2 * k - 1) : ℝ) *
          Audit.A2487s1.tangentNumber (2 * k - 1) *
          Audit.A2487s1.tangentNumber (2 * (m - k) + 1) := by
    intro m
    unfold Audit.A2487.convolution
    apply Finset.sum_congr rfl
    intro k hk
    unfold Audit.A2487.tangentNumber Audit.A2487s1.tangentNumber
    have harith : 2 * (m - k + 1) - 1 = 2 * (m - k) + 1 := by omega
    rw [harith]
  have eTang : ∀ m : ℕ,
      Audit.A2487s1.tangentNumber (2 * m - 1) = Audit.A2487.tangentNumber m := by
    intro m
    rfl
  have eTangSucc : ∀ m : ℕ,
      Audit.A2487s1.tangentNumber (2 * m + 1) = Audit.A2487.tangentNumber (m + 1) := by
    intro m
    unfold Audit.A2487s1.tangentNumber Audit.A2487.tangentNumber
    have harith : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
    rw [harith]
  constructor
  · intro h m hm
    obtain ⟨h1, h2, h3⟩ := h m hm
    refine ⟨?_, ?_, ?_⟩
    · rw [eTang m, h1, eFirst m hm]
    · rw [eTang m, h2, eWeighted m hm]
    · rw [eTangSucc m, h3, eConv m]
  · intro h m hm
    obtain ⟨h1, h2, h3⟩ := h m hm
    refine ⟨?_, ?_, ?_⟩
    · rw [eTang m, ← eFirst m hm] at h1
      exact h1
    · rw [eTang m, ← eWeighted m hm] at h2
      exact h2
    · rw [eTangSucc m, ← eConv m] at h3
      exact h3

end Sub.S2487s1
