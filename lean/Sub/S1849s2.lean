import Mathlib
import Audit.A1849
import Audit.A1849s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1849s2

theorem solution : Audit.A1849.claim_2 ↔ Audit.A1849s2.claim_1 := by
  have keyInt : ∀ k n : ℤ, 2 ≤ k → 5 * k - 1 < n →
      Audit.A1849s2.binomInt (k - 1) 2 + (n - k + 1) * (k - 1) + (n - k + 1) / 2 - ((n - 5) + 4 * (k - 1) + 2) =
      Audit.A1849s2.binomInt (k - 2) 2 + (n - 5 - (k - 1) + 1) * (k - 2) + (n - 5 - 3 * (k - 1) + 1) / 2 + (k - 1) := by
    intro k n hk hn
    have hb : Audit.A1849s2.binomInt (k - 1) 2 = Audit.A1849s2.binomInt (k - 2) 2 + (k - 2) := by
      unfold Audit.A1849s2.binomInt
      have hm : ((k - 1).toNat) = ((k - 2).toNat) + 1 := by omega
      have hcastm : (((k - 2).toNat : ℕ) : ℤ) = k - 2 := by omega
      rw [hm, Nat.choose_succ_succ]
      simp only [Nat.choose_one_right, Nat.cast_add, hcastm]
      show k - 2 + (((k - 2).toNat.choose 2 : ℕ) : ℤ) = (((k - 2).toNat.choose 2 : ℕ) : ℤ) + (k - 2)
      ring
    have hd : (n - k + 1) / 2 = (n - 5 - 3 * (k - 1) + 1) / 2 + (k + 1) := by omega
    rw [hb, hd]
    ring
  have castL : ∀ n k : ℕ, 2 ≤ k → 5 * k - 1 < n →
      ((Audit.A1849.printedDeletionBound n k : ℕ) : ℤ) =
      Audit.A1849s2.binomInt ((k : ℤ) - 1) 2 + ((n : ℤ) - (k : ℤ) + 1) * ((k : ℤ) - 1) + ((n : ℤ) - (k : ℤ) + 1) / 2 - (((n : ℤ) - 5) + 4 * ((k : ℤ) - 1) + 2) := by
    intro n k hk hn
    have hSle : (n - 5) + 4 * (k - 1) + 2 ≤ Nat.choose (k - 1) 2 + (n - k + 1) * (k - 1) + (n - k + 1) / 2 := by
      obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, n = 5 * a + 10 + b := ⟨n - (5 * a + 10), by omega⟩
      have e1 : 5 * a + 10 + b - (a + 2) + 1 = 4 * a + b + 9 := by omega
      have e2 : 5 * a + 10 + b - 5 = 5 * a + b + 5 := by omega
      have e3 : a + 2 - 1 = a + 1 := by omega
      rw [e1, e2, e3]
      have hprod : (4 * a + b + 9) * (a + 1) = (4 * a + b + 9) + (4 * a + b + 9) * a := by ring
      have hge : 4 * a ≤ (4 * a + b + 9) * a := by
        gcongr
        omega
      have hc : 0 ≤ Nat.choose (a + 1) 2 := Nat.zero_le _
      omega
    unfold Audit.A1849.printedDeletionBound Audit.A1849.joinNumerical Audit.A1849s2.binomInt
    have e1 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by omega
    have e2 : (((n - k + 1 : ℕ)) : ℤ) = (n : ℤ) - (k : ℤ) + 1 := by omega
    have e3 : (((n - 5 : ℕ)) : ℤ) = (n : ℤ) - 5 := by omega
    have e4 : (k - 1 : ℕ) = ((k : ℤ) - 1).toNat := by omega
    rw [Nat.cast_sub hSle]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_ediv, e1, e2, e3]
    rw [e4]
  have castR : ∀ n k : ℕ, 2 ≤ k → 5 * k - 1 < n →
      ((Audit.A1849.printedComparison n k : ℕ) : ℤ) =
      Audit.A1849s2.binomInt ((k : ℤ) - 2) 2 + ((n : ℤ) - 5 - ((k : ℤ) - 1) + 1) * ((k : ℤ) - 2) + ((n : ℤ) - 5 - 3 * ((k : ℤ) - 1) + 1) / 2 := by
    intro n k hk hn
    unfold Audit.A1849.printedComparison Audit.A1849s2.binomInt
    have e1 : (((k - 2 : ℕ)) : ℤ) = (k : ℤ) - 2 := by omega
    have e2 : (((n - 5 - (k - 1) + 1 : ℕ)) : ℤ) = (n : ℤ) - 5 - ((k : ℤ) - 1) + 1 := by omega
    have e3 : (((n - 5 - 3 * (k - 1) + 1 : ℕ)) : ℤ) = (n : ℤ) - 5 - 3 * ((k : ℤ) - 1) + 1 := by omega
    have e4 : (k - 2 : ℕ) = ((k : ℤ) - 2).toNat := by omega
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_ediv, e1, e2, e3]
    rw [e4]
  constructor
  · intro h k n hk hn
    have hkN : 2 ≤ k.toNat := by omega
    have hnN : 5 * k.toNat - 1 < n.toNat := by omega
    have hspec := h n.toNat k.toNat hkN hnN
    have hcast := castL n.toNat k.toNat hkN hnN
    have hcast2 := castR n.toNat k.toNat hkN hnN
    have hki := keyInt k n hk hn
    have ek : (((k.toNat : ℕ)) : ℤ) = k := by omega
    have en : (((n.toNat : ℕ)) : ℤ) = n := by omega
    rw [ek, en] at hcast hcast2
    have hspecInt : ((Audit.A1849.printedDeletionBound n.toNat k.toNat : ℕ) : ℤ) = ((Audit.A1849.printedComparison n.toNat k.toNat : ℕ) : ℤ) := by exact_mod_cast hspec
    omega
  · intro h n k hk hn
    have hkZ : (2 : ℤ) ≤ (k : ℤ) := by omega
    have hnZ : 5 * (k : ℤ) - 1 < (n : ℤ) := by omega
    have hspec := h (k : ℤ) (n : ℤ) hkZ hnZ
    have hki := keyInt (k : ℤ) (n : ℤ) hkZ hnZ
    have hcast := castL n k hk hn
    have hcast2 := castR n k hk hn
    have heq : ((Audit.A1849.printedDeletionBound n k : ℕ) : ℤ) = ((Audit.A1849.printedComparison n k : ℕ) : ℤ) := by omega
    exact_mod_cast heq

end Sub.S1849s2
