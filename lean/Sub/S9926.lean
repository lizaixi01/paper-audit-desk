import Mathlib
import Audit.A9007

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9926

open Audit.A9007

theorem aux681_delay {ι : Type} (t p : ι → ℝ) (j k : ι) :
    (faDelayOne t p j k = 0 ∧ t k < t j ∧ p k < t j) ∨
    (faDelayOne t p j k = t j ∧
      ((t j ≤ t k ∧ t k < p j ∧ p k < p j) ∨
       (t k < t j ∧ t j ≤ p k ∧ p k < p j))) ∨
    (faDelayOne t p j k = t j + p j ∧ (p k < p j → p j ≤ t k) ∧
      (t j ≤ t k ∨ t j ≤ p k)) := by
  unfold faDelayOne faPairOrder faChain faSumBefore faOpDur
  simp only [faMerge]
  split_ifs <;> simp_all <;> aesop

theorem prove_claim_1 : Audit.A9007.claim_1 := by
  intro α _ _ t p hnonneg hgen μ ν hparam j k hjk hsigma hred
  obtain ⟨htnn, hpnn⟩ := hnonneg
  obtain ⟨htinj, hpinj, hsiginj, htp, htsig, hpsig⟩ := hgen
  obtain ⟨hμ1, hν0, hν1, hμν, hparam2⟩ := hparam
  have hμ0 : 0 < μ := by linarith
  have hpos : ∀ i, 0 < t i ∧ 0 < p i := by
    intro i
    constructor
    · rcases (htnn i).eq_or_lt with h | h
      · exfalso
        apply hpsig i i
        simp [faSigma, ← h]
      · exact h
    · rcases (hpnn i).eq_or_lt with h | h
      · exfalso
        apply htsig i i
        simp [faSigma, ← h]
      · exact h
  have htj := (hpos j).1
  have hpj := (hpos j).2
  have htk := (hpos k).1
  have hpk := (hpos k).2
  have hne_t : t j ≠ t k := fun h => hjk (htinj j k h)
  have hne_p : p j ≠ p k := fun h => hjk (hpinj j k h)
  have hne_tp : t j ≠ p k := htp j k
  have hne_pt : p j ≠ t k := fun h => htp k j h.symm
  have hne_j : t j ≠ p j := htp j j
  have hne_k : t k ≠ p k := htp k k
  simp only [faRed, faImbalanced, faM] at hred
  have hspos : 0 < t j + p j := by positivity
  have hMs : max (t j) (p j) ≤ t j + p j := by
    rcases max_choice (t j) (p j) with h | h <;> rw [h] <;> linarith
  have hgoal : faDelayOne t p j k + faDelayOne t p k j ≤
      max ((2 * μ + 1) / (μ + 1)) (1 + ν) * (t j + p j) := by
    by_cases himb : μ * min (t j) (p j) ≤ max (t j) (p j)
    · have hμν1 : 1 < μ * ν := by
        have h := mul_lt_mul_of_pos_left hμν hν0
        rw [mul_one_div_cancel hν0.ne', mul_comm ν μ] at h
        exact h
      have hMpos : 0 < max (t j) (p j) := lt_of_lt_of_le htj (le_max_left _ _)
      have hmν : min (t j) (p j) < ν * max (t j) (p j) := by
        have hlt : μ * min (t j) (p j) < μ * (ν * max (t j) (p j)) :=
          lt_of_le_of_lt himb (by
            nlinarith [mul_lt_mul_of_pos_right hμν1 hMpos])
        exact lt_of_mul_lt_mul_left hlt hμ0.le
      have hredfail : max (t j) (p j) < t k ∨ t k < ν * max (t j) (p j) ∨
          p k < ν * t k := by
        by_contra h
        push_neg at h
        exact hred ⟨himb, h.1, h.2.1, h.2.2⟩
      have hD : faDelayOne t p j k + faDelayOne t p k j ≤
          (1 + ν) * (t j + p j) := by
        by_cases hab : t j ≤ p j
        · have hM : max (t j) (p j) = p j := max_eq_right hab
          have hm : min (t j) (p j) = t j := min_eq_left hab
          rw [hM, hm] at hmν
          rw [hM] at hredfail
          rcases aux681_delay t p j k with ⟨hDj, h1, h2⟩ | ⟨hDj, h1⟩ | ⟨hDj, h1, h2⟩ <;>
            rcases aux681_delay t p k j with ⟨hDk, h3, h4⟩ | ⟨hDk, h3⟩ | ⟨hDk, h3, h4⟩ <;>
            (first | (rcases h1 with (⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩)) | skip) <;>
            (first | (rcases h3 with (⟨h3a, h3b, h3c⟩ | ⟨h3a, h3b, h3c⟩)) | skip) <;>
            rcases lt_or_gt_of_ne (show p k ≠ p j from fun h => hne_p h.symm) with hdb | hbd <;>
            rw [hDj, hDk] <;>
            (first | (specialize h1 hdb) | skip) <;>
            (first | (specialize h3 hbd) | skip) <;>
            (first | (have h1s : p j < t k := lt_of_le_of_ne h1 hne_pt) | skip) <;>
            (first | (have h3s : p k < t j :=
              lt_of_le_of_ne h3 (fun h => hne_tp h.symm)) | skip) <;>
            (first | (rcases h2 with h2 | h2) | skip) <;>
            (first | (rcases h4 with h4 | h4) | skip) <;>
            rcases hredfail with hr | hr | hr <;>
            rcases lt_or_gt_of_ne hne_t with hlt | hlt <;>
            first
              | linarith [mul_le_mul_of_nonneg_left hMs hν0.le,
                  mul_le_mul_of_nonneg_left (show t j ≤ t j + p j by linarith) hν0.le,
                  mul_le_mul_of_nonneg_left (show p j ≤ t j + p j by linarith) hν0.le]
              | nlinarith [mul_le_mul_of_nonneg_left hMs hν0.le,
                  mul_le_mul_of_nonneg_left (show t j ≤ t j + p j by linarith) hν0.le,
                  mul_le_mul_of_nonneg_left (show p j ≤ t j + p j by linarith) hν0.le]
        · have hab' : p j ≤ t j := le_of_not_ge hab
          have hM : max (t j) (p j) = t j := max_eq_left hab'
          have hm : min (t j) (p j) = p j := min_eq_right hab'
          rw [hM, hm] at hmν
          rw [hM] at hredfail
          rcases aux681_delay t p j k with ⟨hDj, h1, h2⟩ | ⟨hDj, h1⟩ | ⟨hDj, h1, h2⟩ <;>
            rcases aux681_delay t p k j with ⟨hDk, h3, h4⟩ | ⟨hDk, h3⟩ | ⟨hDk, h3, h4⟩ <;>
            (first | (rcases h1 with (⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩)) | skip) <;>
            (first | (rcases h3 with (⟨h3a, h3b, h3c⟩ | ⟨h3a, h3b, h3c⟩)) | skip) <;>
            rcases lt_or_gt_of_ne (show p k ≠ p j from fun h => hne_p h.symm) with hdb | hbd <;>
            rw [hDj, hDk] <;>
            (first | (specialize h1 hdb) | skip) <;>
            (first | (specialize h3 hbd) | skip) <;>
            (first | (have h1s : p j < t k := lt_of_le_of_ne h1 hne_pt) | skip) <;>
            (first | (have h3s : p k < t j :=
              lt_of_le_of_ne h3 (fun h => hne_tp h.symm)) | skip) <;>
            (first | (rcases h2 with h2 | h2) | skip) <;>
            (first | (rcases h4 with h4 | h4) | skip) <;>
            rcases hredfail with hr | hr | hr <;>
            rcases lt_or_gt_of_ne hne_t with hlt | hlt <;>
            first
              | linarith [mul_le_mul_of_nonneg_left hMs hν0.le,
                  mul_le_mul_of_nonneg_left (show t j ≤ t j + p j by linarith) hν0.le,
                  mul_le_mul_of_nonneg_left (show p j ≤ t j + p j by linarith) hν0.le]
              | nlinarith [mul_le_mul_of_nonneg_left hMs hν0.le,
                  mul_le_mul_of_nonneg_left (show t j ≤ t j + p j by linarith) hν0.le,
                  mul_le_mul_of_nonneg_left (show p j ≤ t j + p j by linarith) hν0.le]
      calc faDelayOne t p j k + faDelayOne t p k j
          ≤ (1 + ν) * (t j + p j) := hD
        _ ≤ max ((2 * μ + 1) / (μ + 1)) (1 + ν) * (t j + p j) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hspos.le
    · have hD : faDelayOne t p j k + faDelayOne t p k j ≤
          (t j + p j) + max (t j) (p j) := by
        by_cases hab : t j ≤ p j
        · have hM : max (t j) (p j) = p j := max_eq_right hab
          rw [hM]
          rcases aux681_delay t p j k with ⟨hDj, h1, h2⟩ | ⟨hDj, h1⟩ | ⟨hDj, h1, h2⟩ <;>
            rcases aux681_delay t p k j with ⟨hDk, h3, h4⟩ | ⟨hDk, h3⟩ | ⟨hDk, h3, h4⟩ <;>
            (first | (rcases h1 with (⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩)) | skip) <;>
            (first | (rcases h3 with (⟨h3a, h3b, h3c⟩ | ⟨h3a, h3b, h3c⟩)) | skip) <;>
            rcases lt_or_gt_of_ne (show p k ≠ p j from fun h => hne_p h.symm) with hdb | hbd <;>
            rw [hDj, hDk] <;>
            (first | (specialize h1 hdb) | skip) <;>
            (first | (specialize h3 hbd) | skip) <;>
            (first | (have h1s : p j < t k := lt_of_le_of_ne h1 hne_pt) | skip) <;>
            (first | (have h3s : p k < t j :=
              lt_of_le_of_ne h3 (fun h => hne_tp h.symm)) | skip) <;>
            (first | (rcases h2 with h2 | h2) | skip) <;>
            (first | (rcases h4 with h4 | h4) | skip) <;>
            rcases lt_or_gt_of_ne hne_t with hlt | hlt <;>
            linarith
        · have hab' : p j ≤ t j := le_of_not_ge hab
          have hM : max (t j) (p j) = t j := max_eq_left hab'
          rw [hM]
          rcases aux681_delay t p j k with ⟨hDj, h1, h2⟩ | ⟨hDj, h1⟩ | ⟨hDj, h1, h2⟩ <;>
            rcases aux681_delay t p k j with ⟨hDk, h3, h4⟩ | ⟨hDk, h3⟩ | ⟨hDk, h3, h4⟩ <;>
            (first | (rcases h1 with (⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩)) | skip) <;>
            (first | (rcases h3 with (⟨h3a, h3b, h3c⟩ | ⟨h3a, h3b, h3c⟩)) | skip) <;>
            rcases lt_or_gt_of_ne (show p k ≠ p j from fun h => hne_p h.symm) with hdb | hbd <;>
            rw [hDj, hDk] <;>
            (first | (specialize h1 hdb) | skip) <;>
            (first | (specialize h3 hbd) | skip) <;>
            (first | (have h1s : p j < t k := lt_of_le_of_ne h1 hne_pt) | skip) <;>
            (first | (have h3s : p k < t j :=
              lt_of_le_of_ne h3 (fun h => hne_tp h.symm)) | skip) <;>
            (first | (rcases h2 with h2 | h2) | skip) <;>
            (first | (rcases h4 with h4 | h4) | skip) <;>
            rcases lt_or_gt_of_ne hne_t with hlt | hlt <;>
            linarith
      have hfrac : ((2 * μ + 1) / (μ + 1)) * (t j + p j) ≥
          (t j + p j) + max (t j) (p j) := by
        have hsm : t j + p j = max (t j) (p j) + min (t j) (p j) :=
          (max_add_min (t j) (p j)).symm
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < μ + 1)]
        nlinarith [himb, hsm, mul_le_mul_of_nonneg_right hD (show (0:ℝ) ≤ μ + 1 by linarith)]
      calc faDelayOne t p j k + faDelayOne t p k j
          ≤ (t j + p j) + max (t j) (p j) := hD
        _ ≤ ((2 * μ + 1) / (μ + 1)) * (t j + p j) := hfrac
        _ ≤ max ((2 * μ + 1) / (μ + 1)) (1 + ν) * (t j + p j) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hspos.le
  rw [faRho, faD, faDStar]
  have hmin : min (faSigma t p j) (faSigma t p k) = t j + p j := by
    rw [min_eq_left hsigma.le]
    rfl
  rw [hmin, div_le_iff₀ hspos]
  exact hgoal

end Sub.S9926
