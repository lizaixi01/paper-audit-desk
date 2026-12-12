import Mathlib
import Audit.A2548
import Audit.A2548s8

set_option autoImplicit false

namespace Sub.S2548s8

theorem second_eSeq_eq_cast {p u : ℕ} (hp0 : 0 < p) :
    Audit.A2548s8.eSeq p u = (Audit.A2548.ebit p u : ZMod 2) := by
  have hq : Audit.A2548s8.qEuler (2 * p) u = Audit.A2548.eulerQ (2 * p) u := rfl
  have hpR : (0 : ℚ) < 2 * (p : ℚ) := by
    have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp0
    linarith
  have hltiff : ((Audit.A2548.eulerQ (2 * p) u : ℚ) / (2 * (p : ℚ)) < 1 / 2) ↔
      Audit.A2548.eulerQ (2 * p) u < p := by
    rw [div_lt_iff₀ hpR]
    have he : (1 / 2 : ℚ) * (2 * (p : ℚ)) = (p : ℚ) := by ring
    rw [he]
    exact Nat.cast_lt
  unfold Audit.A2548s8.eSeq Audit.A2548.ebit
  rw [hq]
  by_cases hle : p ≤ Audit.A2548.eulerQ (2 * p) u
  · rw [if_pos hle, if_neg (by rw [hltiff]; omega)]
    simp
  · rw [if_neg hle, if_pos (by rw [hltiff]; omega)]
    simp

theorem second_eSeq_ne_zero_iff {p u : ℕ} (hp0 : 0 < p) :
    Audit.A2548s8.eSeq p u ≠ 0 ↔ Audit.A2548.ebit p u ≠ 0 := by
  rw [second_eSeq_eq_cast hp0]
  unfold Audit.A2548.ebit
  split_ifs <;> simp

theorem second_wtC_eq_first (p j : ℕ) (hp0 : 0 < p) :
    Audit.A2548s8.wtC p j = Audit.A2548.wtC p j := by
  unfold Audit.A2548s8.wtC Audit.A2548s8.wtOf Audit.A2548s8.Cvec Audit.A2548.wtC
  congr 1
  apply Finset.filter_congr
  intro t _
  exact second_eSeq_ne_zero_iff hp0

theorem second_wtD_eq_first (p j : ℕ) (hp0 : 0 < p) :
    Audit.A2548s8.wtD p j = Audit.A2548.wtD p j := by
  unfold Audit.A2548s8.wtD Audit.A2548s8.wtOf Audit.A2548s8.Dvec Audit.A2548.wtD
  congr 1
  apply Finset.filter_congr
  intro t _
  show Audit.A2548s8.eSeq p (j + t * p + p ^ 2) ≠ 0 ↔
    Audit.A2548.ebit p (j + p ^ 2 + t * p) ≠ 0
  have earg : j + t * p + p ^ 2 = j + p ^ 2 + t * p := by ring
  rw [earg]
  exact second_eSeq_ne_zero_iff hp0

theorem second_wtE_eq_first (p j : ℕ) (hp0 : 0 < p) :
    Audit.A2548s8.wtE p j = Audit.A2548.wtE p j := by
  unfold Audit.A2548s8.wtE Audit.A2548s8.wtOf Audit.A2548s8.Evec Audit.A2548s8.Cvec
    Audit.A2548s8.Dvec Audit.A2548.wtE
  congr 1
  apply Finset.filter_congr
  intro t _
  show (Audit.A2548s8.eSeq p (j + t * p) +
      Audit.A2548s8.eSeq p (j + t * p + p ^ 2) ≠ 0) ↔
    ((Audit.A2548.ebit p (j + t * p) : ZMod 2) +
      (Audit.A2548.ebit p (j + p ^ 2 + t * p) : ZMod 2) ≠ 0)
  have earg : j + t * p + p ^ 2 = j + p ^ 2 + t * p := by ring
  rw [earg, second_eSeq_eq_cast hp0, second_eSeq_eq_cast hp0]

theorem second_wtB_eq_first (p j : ℕ) (hp0 : 0 < p) :
    Audit.A2548s8.wtB p j = Audit.A2548.wtB p j := by
  unfold Audit.A2548s8.wtB Audit.A2548s8.wtOf Audit.A2548.wtB
  congr 1
  apply Finset.filter_congr
  intro t _
  show (Audit.A2548s8.Bvec p j t ≠ 0) ↔ Audit.A2548.ebit p (j + t * p) ≠ 0
  by_cases htp : t < p
  · unfold Audit.A2548s8.Bvec
    rw [if_pos htp]
    exact second_eSeq_ne_zero_iff hp0
  · unfold Audit.A2548s8.Bvec
    rw [if_neg htp]
    have earg : j + (t - p) * p + p ^ 2 = j + t * p := by
      obtain ⟨s, rfl⟩ : ∃ s, t = p + s := ⟨t - p, by omega⟩
      have hsub : p + s - p = s := by omega
      rw [hsub]
      ring
    rw [earg]
    exact second_eSeq_ne_zero_iff hp0

theorem solution : Audit.A2548.claim_8 ↔ Audit.A2548s8.claim_1 := by
  constructor
  · intro h p hp h3 hodd j hj
    have hp0 : 0 < p := by omega
    have h8 := h p hp h3 j hj
    rw [second_wtB_eq_first p j hp0, second_wtC_eq_first p j hp0,
      second_wtD_eq_first p j hp0, second_wtE_eq_first p j hp0]
    exact ⟨h8.1, h8.2⟩
  · intro h p hp h3 j hj
    have hp0 : 0 < p := by omega
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have h1 := h p hp h3 hodd j hj
    rw [second_wtB_eq_first p j hp0, second_wtC_eq_first p j hp0,
      second_wtD_eq_first p j hp0, second_wtE_eq_first p j hp0] at h1
    exact ⟨h1.1, h1.2.1, h1.2.2⟩

end Sub.S2548s8
