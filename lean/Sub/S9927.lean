import Mathlib
import Audit.A9007

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9927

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
  split_ifs <;> simp_all

theorem prove_claim_2 : Audit.A9007.claim_2 := by
  intro α _ _ t p hnonneg hgen μ ν hparam k r s hspec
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
  obtain ⟨hrP, ⟨s0, hs0r, hs0k⟩, himbr, himbk, ⟨x, hrx, hkx⟩, hνtr,
    hds, hd, hdsGmin, hdsBmin, hdG, hdB⟩ := hspec
  simp only [faRed, faImbalanced, faM] at hs0r hs0k himbr himbk
  have htrlt : t r < t k := by
    have h := hrP
    simp only [faP, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1
  have hrk : r ≠ k := fun h => by rw [h] at htrlt; exact lt_irrefl _ htrlt
  have hne_p : p r ≠ p k := fun h => hrk (hpinj r k h)
  have htr := (hpos r).1
  have hpr := (hpos r).2
  have htk := (hpos k).1
  have hpk := (hpos k).2
  -- p r and p k are the maxima, with μ * t ≤ p
  have hμν1 : 1 < μ * ν := by
    have h := mul_lt_mul_of_pos_left hμν hν0
    rw [mul_one_div_cancel hν0.ne', mul_comm ν μ] at h
    exact h
  have hprmax : μ * t r ≤ p r := by
    by_contra hcon
    push Not at hcon
    have himb : μ * min (t r) (p r) ≤ max (t r) (p r) := himbr
    have hred : ν * t r ≤ p r := hs0r.2.2.2
    rcases le_total (t r) (p r) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at himb
      linarith
    · rw [min_eq_right hle, max_eq_left hle] at himb
      nlinarith [himb, hred, mul_lt_mul_of_pos_right hμν1 htr]
  have hpkmax : μ * t k ≤ p k := by
    by_contra hcon
    push Not at hcon
    have himb : μ * min (t k) (p k) ≤ max (t k) (p k) := himbk
    have hred : ν * t k ≤ p k := hs0k.2.2.2
    rcases le_total (t k) (p k) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at himb
      linarith
    · rw [min_eq_right hle, max_eq_left hle] at himb
      nlinarith [himb, hred, mul_lt_mul_of_pos_right hμν1 htk]
  have hsigmapos : 0 < min (t r + p r) (t k + p k) := by positivity
  have hDstar : faDStar t p r k = min (t r + p r) (t k + p k) := rfl
  have hD : faD t p r k = faDelayOne t p r k + faDelayOne t p k r := rfl
  have hbound : faD t p r k ≤
      (1 + 1 / (ν * (μ + 1))) * faDStar t p r k := by
    rw [hD, hDstar]
    have hε : (0:ℝ) < 1 / (ν * (μ + 1)) := by positivity
    have hsig_r : ν * (μ + 1) * t k ≤ t r + p r := by
      nlinarith [hνtr, hprmax, mul_le_mul_of_nonneg_left hνtr hμ0.le]
    rcases lt_trichotomy (p r) (p k) with hpp | hpp | hpp
    · -- p r < p k : delay k r ≤ t k, delay r k ≤ t r + p r = min sigma
      have hmin : min (t r + p r) (t k + p k) = t r + p r :=
        min_eq_left (by linarith)
      rw [hmin]
      have hDkr : faDelayOne t p k r ≤ t k := by
        rcases aux681_delay t p k r with ⟨h, h1, h2⟩ | ⟨h, h1⟩ | ⟨h, h1, h2⟩
        · rw [h]; linarith
        · rw [h]
        · exfalso
          have hpkle : p k ≤ t r := h1 hpp
          nlinarith [hprmax, hpp, hpkle, htr]
      have hDrk : faDelayOne t p r k ≤ t r + p r := by
        rcases aux681_delay t p r k with ⟨h, h1, h2⟩ | ⟨h, h1⟩ | ⟨h, h1, h2⟩ <;>
          rw [h] <;> linarith
      have htkle : t k ≤ (1 / (ν * (μ + 1))) * (t r + p r) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : (0:ℝ) < ν * (μ + 1))]
        nlinarith [hsig_r]
      calc faDelayOne t p r k + faDelayOne t p k r
          ≤ (t r + p r) + t k := by linarith
        _ ≤ (t r + p r) + (1 / (ν * (μ + 1))) * (t r + p r) := by linarith
        _ = (1 + 1 / (ν * (μ + 1))) * (t r + p r) := by ring
    · exact absurd hpp hne_p
    · -- p k < p r : delay r k ≤ t r, delay k r ≤ t k + p k
      have hDrk : faDelayOne t p r k ≤ t r := by
        rcases aux681_delay t p r k with ⟨h, h1, h2⟩ | ⟨h, h1⟩ | ⟨h, h1, h2⟩
        · rw [h]; linarith
        · rw [h]
        · exfalso
          have hprle : p r ≤ t k := h1 hpp
          nlinarith [hpkmax, hpp, hprle, htk]
      have hDkr : faDelayOne t p k r ≤ t k + p k := by
        rcases aux681_delay t p k r with ⟨h, h1, h2⟩ | ⟨h, h1⟩ | ⟨h, h1, h2⟩ <;>
          rw [h] <;> linarith
      have htkle : t k ≤ (1 / (ν * (μ + 1))) * (t r + p r) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : (0:ℝ) < ν * (μ + 1))]
        nlinarith [hsig_r]
      have hminle : min (t r + p r) (t k + p k) ≤ t r + p r := min_le_left _ _
      have hminle2 : min (t r + p r) (t k + p k) ≤ t k + p k := min_le_right _ _
      rcases le_total (t r + p r) (t k + p k) with hle | hle
      · rw [min_eq_left hle]
        calc faDelayOne t p r k + faDelayOne t p k r
            ≤ t r + (t k + p k) := by linarith
          _ ≤ (t r + p r) + t k := by linarith
          _ ≤ (t r + p r) + (1 / (ν * (μ + 1))) * (t r + p r) := by linarith
          _ = (1 + 1 / (ν * (μ + 1))) * (t r + p r) := by ring
      · rw [min_eq_right hle]
        have htrle : t r ≤ (1 / (ν * (μ + 1))) * (t k + p k) := by
          rw [div_mul_eq_mul_div, one_mul,
            le_div_iff₀ (by positivity : (0:ℝ) < ν * (μ + 1))]
          nlinarith [hνtr, hpkmax, mul_le_mul_of_nonneg_left hνtr hμ0.le,
            mul_pos hν0 htk]
        calc faDelayOne t p r k + faDelayOne t p k r
            ≤ t r + (t k + p k) := by linarith
          _ ≤ (1 / (ν * (μ + 1))) * (t k + p k) + (t k + p k) := by linarith
          _ = (1 + 1 / (ν * (μ + 1))) * (t k + p k) := by ring
  constructor
  · have hmin : ν * t k ≤ min (t r) (t k) := by
      apply le_min hνtr
      nlinarith [hν1, htk]
    linarith [hdsGmin]
  · have hdsGpos : 0 < s.dsG := lt_of_lt_of_le (lt_min htr htk) hdsGmin
    have hDstarpos : 0 < faDStar t p r k := by rw [hDstar]; exact hsigmapos
    rw [div_le_iff₀ hdsGpos]
    have heq : s.dG * faDStar t p r k = s.dsG * faD t p r k := hdG
    have hmul : s.dG * faDStar t p r k ≤
        (1 + 1 / (ν * (μ + 1))) * s.dsG * faDStar t p r k := by
      rw [heq]
      calc s.dsG * faD t p r k
          ≤ s.dsG * ((1 + 1 / (ν * (μ + 1))) * faDStar t p r k) :=
            mul_le_mul_of_nonneg_left hbound hdsGpos.le
        _ = (1 + 1 / (ν * (μ + 1))) * s.dsG * faDStar t p r k := by ring
    exact le_of_mul_le_mul_right hmul hDstarpos

end Sub.S9927
