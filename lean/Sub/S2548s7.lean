import Mathlib
import Audit.A2548
import Audit.A2548s7

set_option autoImplicit false

namespace Sub.S2548s7

theorem solution : Audit.A2548.claim_7 ↔ Audit.A2548s7.claim_1 := by
  have hq : ∀ m u : ℕ, Audit.A2548.eulerQ m u = Audit.A2548s7.eulerQuotient m u := by
    intro m u
    unfold Audit.A2548.eulerQ Audit.A2548s7.eulerQuotient
    by_cases h : Nat.Coprime m u
    · have hg : Nat.gcd m u = 1 := h
      simp [h, hg]
    · have hg : ¬ Nat.gcd m u = 1 := h
      simp [h, hg]
  have hebit : ∀ p u : ℕ, 0 < p → Audit.A2548.ebit p u = Audit.A2548s7.binarySeq p u := by
    intro p u hp0
    unfold Audit.A2548.ebit Audit.A2548s7.binarySeq
    rw [hq (2 * p) u]
    have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp0
    have h2p : (0 : ℚ) < 2 * (p : ℚ) := by linarith
    have hlt_iff : ∀ q : ℕ, ((q : ℚ) / (2 * (p : ℚ)) < 1 / 2) ↔ q < p := by
      intro q
      rw [div_lt_iff₀ h2p]
      have heq : (1 / 2 : ℚ) * (2 * (p : ℚ)) = (p : ℚ) := by ring
      rw [heq]
      constructor
      · intro hq'
        exact_mod_cast hq'
      · intro hq'
        exact_mod_cast hq'
    by_cases hle : p ≤ Audit.A2548s7.eulerQuotient (2 * p) u
    · have hnotlt : ¬ ((Audit.A2548s7.eulerQuotient (2 * p) u : ℚ) / (2 * (p : ℚ)) < 1 / 2) := by
        intro hlt
        have hltp := (hlt_iff _).mp hlt
        omega
      rw [if_pos hle, if_neg hnotlt]
    · have hlt2 : (Audit.A2548s7.eulerQuotient (2 * p) u : ℚ) / (2 * (p : ℚ)) < 1 / 2 :=
        (hlt_iff _).mpr (by omega)
      rw [if_neg hle, if_pos hlt2]
  have hwt : ∀ p i : ℕ, 0 < p → Audit.A2548.wtA p i = Audit.A2548s7.wtA p i := by
    intro p i hp0
    unfold Audit.A2548.wtA Audit.A2548s7.wtA
    congr 1
    apply Finset.filter_congr
    intro t _
    simp [hebit p (i + 2 * t * p) hp0]
  constructor
  · intro h p i hp h3 _hodd _hi hlt
    have hp0 : 0 < p := by omega
    have hh := h p hp h3 i hlt
    rw [hwt p i hp0] at hh
    by_cases hc : Nat.gcd i (2 * p) = 1
    · rw [if_pos hc]
      have hc' : Nat.Coprime i (2 * p) := hc
      rw [if_pos hc'] at hh
      exact hh
    · rw [if_neg hc]
      have hc' : ¬ Nat.Coprime i (2 * p) := hc
      rw [if_neg hc'] at hh
      exact hh
  · intro h p hp h3 i hlt
    have hp0 : 0 < p := by omega
    have hodd : Odd p := Audit.A2548.aux_odd_prime hp h3
    have hh := h p i hp h3 hodd (Nat.zero_le i) hlt
    rw [← hwt p i hp0] at hh
    by_cases hc : Nat.Coprime i (2 * p)
    · rw [if_pos hc]
      have hc' : Nat.gcd i (2 * p) = 1 := hc
      rw [if_pos hc'] at hh
      exact hh
    · rw [if_neg hc]
      have hc' : ¬ Nat.gcd i (2 * p) = 1 := hc
      rw [if_neg hc'] at hh
      exact hh

end Sub.S2548s7
