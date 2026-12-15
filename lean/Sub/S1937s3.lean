import Mathlib
import Audit.A1937
import Audit.A1937s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1937s3

theorem solution : Audit.A1937.claim_3 ↔ Audit.A1937s3.claim_1 := by
  have hpoint : ∀ a : ℕ, 0 < a →
      (Audit.A1937.negligibleGap a ↔
        Audit.A1937s3.notSeparated a ∧
        (∀ i : ℕ, 0 < i →
          ((a ^ i) * a ^ (a ^ i) = a ^ (a ^ i + i)) ∧
          (|(a : ℤ) ^ i - ((a ^ i + i : ℕ) : ℤ)| = (i : ℤ))) ∧
        Audit.A1937s3.littleOCondition a) := by
    intro a ha
    have hEquiv : Audit.A1937.negligibleGap a ↔ Audit.A1937s3.littleOCondition a := by
      constructor
      · intro hNeg ε hε
        obtain ⟨K, hK⟩ := exists_nat_gt (ε⁻¹)
        have hKposR : (0 : ℝ) < (K : ℝ) := lt_trans (inv_pos.mpr hε) hK
        have hKpos : 0 < K := Nat.cast_pos.mp hKposR
        obtain ⟨N, hN⟩ := hNeg K hKpos
        refine ⟨N, fun i hi => ?_⟩
        have hNi := hN i hi
        have hdiff : Audit.A1937.rightIndex a i - Audit.A1937.leftIndex a i = i := by
          unfold Audit.A1937.rightIndex Audit.A1937.leftIndex
          omega
        have hmaxNat : max (Audit.A1937.leftIndex a i) (Audit.A1937.rightIndex a i) = a ^ i + i := by
          unfold Audit.A1937.leftIndex Audit.A1937.rightIndex
          exact max_eq_right (Nat.le_add_right _ _)
        rw [hdiff, hmaxNat] at hNi
        have hmax2 : max (a ^ i) (a ^ i + i) = a ^ i + i :=
          max_eq_right (Nat.le_add_right _ _)
        rw [hmax2]
        have hNreal : (K : ℝ) * (i : ℝ) < ((a ^ i + i : ℕ) : ℝ) := by
          exact_mod_cast hNi
        have hεK : (1 : ℝ) < ε * (K : ℝ) := by
          have hmul := mul_lt_mul_of_pos_left hK hε
          rw [mul_inv_cancel₀ (ne_of_gt hε)] at hmul
          exact hmul
        have hiNonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hle1 : (i : ℝ) ≤ ε * ((K : ℝ) * (i : ℝ)) := by
          calc (i : ℝ) = 1 * (i : ℝ) := by ring
            _ ≤ (ε * (K : ℝ)) * (i : ℝ) :=
              mul_le_mul_of_nonneg_right (le_of_lt hεK) hiNonneg
            _ = ε * ((K : ℝ) * (i : ℝ)) := by ring
        have hlt2 : ε * ((K : ℝ) * (i : ℝ)) < ε * ((a ^ i + i : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_left hNreal hε
        linarith
      · intro hLittle k hkpos
        have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
        have hεpos : (0 : ℝ) < ((2 * (k : ℝ))⁻¹) := by positivity
        obtain ⟨N, hN⟩ := hLittle (((2 * (k : ℝ))⁻¹)) hεpos
        refine ⟨N, fun i hi => ?_⟩
        have hNi := hN i hi
        have hmax2 : max (a ^ i) (a ^ i + i) = a ^ i + i :=
          max_eq_right (Nat.le_add_right _ _)
        rw [hmax2] at hNi
        have hdiff : Audit.A1937.rightIndex a i - Audit.A1937.leftIndex a i = i := by
          unfold Audit.A1937.rightIndex Audit.A1937.leftIndex
          omega
        have hmaxNat : max (Audit.A1937.leftIndex a i) (Audit.A1937.rightIndex a i) = a ^ i + i := by
          unfold Audit.A1937.leftIndex Audit.A1937.rightIndex
          exact max_eq_right (Nat.le_add_right _ _)
        rw [hdiff, hmaxNat]
        have hMpos : (0 : ℝ) < ((a ^ i + i : ℕ) : ℝ) := by
          have hposNat : 0 < a ^ i + i := Nat.add_pos_left (pow_pos ha i) i
          exact Nat.cast_pos.mpr hposNat
        have h2kNonneg : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        have hle : (2 * (k : ℝ)) * (i : ℝ) ≤ ((a ^ i + i : ℕ) : ℝ) := by
          calc (2 * (k : ℝ)) * (i : ℝ)
              ≤ (2 * (k : ℝ)) * (((2 * (k : ℝ))⁻¹) * ((a ^ i + i : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hNi h2kNonneg
            _ = ((a ^ i + i : ℕ) : ℝ) := by
                field_simp
        have hkey : (k : ℝ) * (i : ℝ) < ((a ^ i + i : ℕ) : ℝ) := by
          nlinarith
        exact_mod_cast hkey
    constructor
    · intro hNeg
      have ha1 : a ≠ 1 := by
        intro h1
        subst h1
        obtain ⟨N, hN⟩ := hNeg 2 (by norm_num)
        have hNi := hN (N + 1) (Nat.le_add_right N 1)
        unfold Audit.A1937.leftIndex Audit.A1937.rightIndex at hNi
        rw [one_pow] at hNi
        omega
      have hNotSep : Audit.A1937s3.notSeparated a := by
        unfold Audit.A1937s3.notSeparated
        refine ⟨1, ?_⟩
        rw [zpow_one]
        intro hcast
        apply ha1
        exact_mod_cast hcast
      have hExp : ∀ i : ℕ, 0 < i →
          ((a ^ i) * a ^ (a ^ i) = a ^ (a ^ i + i)) ∧
          (|(a : ℤ) ^ i - ((a ^ i + i : ℕ) : ℤ)| = (i : ℤ)) := by
        intro i _
        constructor
        · rw [← pow_add, add_comm i (a ^ i)]
        · have hcast : ((a ^ i + i : ℕ) : ℤ) = (a : ℤ) ^ i + (i : ℤ) := by
            push_cast
            ring
          rw [hcast]
          have hsub : (a : ℤ) ^ i - ((a : ℤ) ^ i + (i : ℤ)) = -((i : ℤ)) := by ring
          rw [hsub, abs_neg]
          exact abs_of_nonneg (Int.ofNat_nonneg i)
      exact ⟨hNotSep, hExp, hEquiv.mp hNeg⟩
    · intro hTriple
      exact hEquiv.mpr hTriple.2.2
  constructor
  · intro h a ha
    exact (hpoint a ha).mp (h a ha)
  · intro h a ha
    exact (hpoint a ha).mpr (h a ha)

end Sub.S1937s3
