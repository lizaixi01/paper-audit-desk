import Mathlib
import Audit.A2514
import Audit.A2514s1

set_option autoImplicit false

namespace Sub.S2514s1

theorem solution : Audit.A2514.claim_1 ↔ Audit.A2514s1.claim_1 := by
  have hIco : ∀ m : ℕ, 1 ≤ m → Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
    intro m hm
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨hx1, by omega⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨hx1, by omega⟩
  have hImage : ∀ m : ℕ, (Finset.range (2 * m)).image (fun i => i + 1) = Finset.Icc 1 (2 * m) := by
    intro m
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    · intro hx
      simp only [Finset.mem_Icc] at hx
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨x - 1, by omega, by omega⟩
  have hFirst : ∀ m : ℕ, 1 ≤ m → Audit.A2514.firstSum m =
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) *
        ((m : ℝ) - (k : ℝ)) ^ (2 * m - 1)) +
      2 * (∑ k ∈ Finset.Icc 1 (m - 1), (-1 : ℝ) ^ k *
        (∑ l ∈ Finset.range (m - k), (-1 : ℝ) ^ l * (Nat.choose (2 * m) l : ℝ) *
          ((m : ℝ) - (k : ℝ) - (l : ℝ)) ^ (2 * m - 1))) := by
    intro m hm
    unfold Audit.A2514.firstSum
    rw [hIco m hm]
  have hWeighted : ∀ m : ℕ, 1 ≤ m → Audit.A2514.weightedSum m =
      ∑ l ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ l * (1 / (2 : ℝ) ^ l) *
        ((1 / (l : ℝ) - 1 / ((m : ℝ) + 1)) * (Nat.choose (2 * m + 1) l : ℝ) *
        (∑ q ∈ Finset.range (l + 1), (Nat.choose l q : ℝ) *
          ((2 * (q : ℝ) - (l : ℝ)) ^ (2 * m)))) := by
    intro m hm
    have hinj : ∀ x ∈ Finset.range (2 * m), ∀ y ∈ Finset.range (2 * m),
        (fun i => i + 1) x = (fun i => i + 1) y → x = y := by
      intro x _ y _ h
      have h2 : x + 1 = y + 1 := h
      omega
    unfold Audit.A2514.weightedSum
    rw [← hImage m, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only []
    ring
  have hConv : ∀ m : ℕ, 1 ≤ m →
      Audit.A2514.convolution Audit.A2514.tangentNumber m =
      ∑ k ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * k - 1) : ℝ) *
        Audit.A2514s1.tanNum (2 * k - 1) *
        Audit.A2514s1.tanNum (2 * (m - k) + 1) := by
    intro m hm
    unfold Audit.A2514.convolution Audit.A2514.tangentNumber Audit.A2514s1.tanNum
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    obtain ⟨hk1, hk2⟩ := hk
    rw [show 2 * (m - k + 1) - 1 = 2 * (m - k) + 1 by omega]
  have hSucc : ∀ m : ℕ, Audit.A2514.tangentNumber (m + 1) =
      Audit.A2514s1.tanNum (2 * m + 1) := by
    intro m
    unfold Audit.A2514.tangentNumber Audit.A2514s1.tanNum
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  unfold Audit.A2514.claim_1 Audit.A2514s1.claim_1
  constructor
  · intro h m hm
    obtain ⟨h1, h2, h3⟩ := h m hm
    refine ⟨?_, ?_, ?_⟩
    · exact h1.trans (hFirst m hm)
    · exact h2.trans (congrArg (fun y : ℝ => (-1 : ℝ) ^ m * y) (hWeighted m hm))
    · exact (hSucc m).symm.trans (h3.trans (hConv m hm))
  · intro h m hm
    obtain ⟨h1, h2, h3⟩ := h m hm
    refine ⟨?_, ?_, ?_⟩
    · exact h1.trans (hFirst m hm).symm
    · exact h2.trans (congrArg (fun y : ℝ => (-1 : ℝ) ^ m * y) (hWeighted m hm).symm)
    · exact (hSucc m).trans (h3.trans (hConv m hm).symm)

end Sub.S2514s1
